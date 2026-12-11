#!/usr/bin/env python3
"""Cone and route benchmark on an atlas-raw/1 extraction (the M1 acceptance item "route and cone
benchmark on the output", PLAN.md §7 and §11).

Loads edges.tsv into CSR adjacency, forward (what a node uses) and reverse (what uses it), then on
each lens times:
  (a) cones from ~200 sampled nodes (uniform, plus the highest in- and out-degree nodes):
      ancestors (everything the node depends on, transitively) and descendants (everything that
      depends on it). Two engines: a vectorised level-synchronous BFS in numpy, and scipy's C BFS
      (csgraph.breadth_first_order), which is closer to what a typed-array loop in the browser does;
  (b) routes between ~30 node pairs: 2/3 drawn so that a directed path exists (the target is a
      random ancestor of the source), 1/3 uniformly random (mostly no path, the expensive case).
      Algorithms: bidirectional BFS (fewest hops), bidirectional Dijkstra (heapq + numpy,
      early exit, optional node budget), and scipy's unidirectional C Dijkstra (full
      single-source run) as a cross-check of the distances. Edge cost u→v = 1/ln(2 + indeg(v)),
      an IDF-like weight on the target (a benchmark weight, not the product's).
Lenses: "all" edges; "type" = statement edges only (side 1 or 3); "nohubs" = all edges except those
into hubs (the top 0.1% of nodes by in-degree, which the browser adjacency excludes, PLAN.md §6.2).

Reports p50/p95/max milliseconds plus the machine-independent work (cone sizes, edges scanned,
nodes settled) as bench.json and bench.md in --out. PLAN.md's browser target is cone p95 < 150 ms
in the worker; the route target is to be set from this benchmark. These Python numbers are the
baseline. Needs numpy and scipy:

    python3 -m venv .venv && .venv/bin/pip install numpy scipy && .venv/bin/python scripts/bench_graph.py ...
    cd pipeline && uv run python ../scripts/bench_graph.py --raw ../.cache/core --out ../.cache/bench-core
"""
from __future__ import annotations

import argparse
import heapq
import json
import math
import os
import platform
import sys
import time
from pathlib import Path

import numpy as np
import scipy
import scipy.sparse as sp
from scipy.sparse.csgraph import breadth_first_order, dijkstra

LENSES = ("all", "type", "nohubs")
HUB_SHARE = 0.001  # PLAN.md §6.2: the top 0.1% of targets by in-degree


def ms_since(t0: float) -> float:
    return (time.perf_counter() - t0) * 1e3


def stats(xs) -> dict:
    a = np.asarray(xs, dtype=float)
    if a.size == 0:
        return {"n": 0}
    return {"n": int(a.size), "p50": float(np.percentile(a, 50)), "p95": float(np.percentile(a, 95)),
            "max": float(a.max()), "mean": float(a.mean())}


def load_edges(path: Path) -> np.ndarray:
    """edges.tsv → int32 array of shape (E, 4): src, dst, side, pos. np.loadtxt's C parser reads
    about 400 MB/s; np.fromfile(sep=" ") is 12x slower."""
    a = np.loadtxt(path, dtype=np.int32, delimiter="\t", ndmin=2)
    if a.size == 0:
        return np.zeros((0, 4), dtype=np.int32)
    if a.shape[1] != 4:
        raise SystemExit(f"{path}: expected 4 columns, got {a.shape[1]}")
    return a


def load_names(path: Path) -> list[str]:
    names = []
    with path.open() as f:
        for line in f:
            d = json.loads(line)
            names.append(d.get("display_name", d["name"]))
    return names


class Graph:
    """CSR adjacency in both directions (int32 offsets and targets, as the browser would ship them)."""

    def __init__(self, src: np.ndarray, dst: np.ndarray, n: int):
        self.n, self.m = n, int(src.size)
        self.fptr, self.fidx = self._csr(src, dst, n)
        self.rptr, self.ridx = self._csr(dst, src, n)
        self.indeg = np.diff(self.rptr).astype(np.int64)
        self.outdeg = np.diff(self.fptr).astype(np.int64)
        self.cost = 1.0 / np.log(2.0 + self.indeg)  # cost of any edge INTO a node
        ones = np.ones(self.m)
        self.F = sp.csr_matrix((ones, self.fidx, self.fptr), shape=(n, n))
        self.R = sp.csr_matrix((ones, self.ridx, self.rptr), shape=(n, n))
        self.FW = sp.csr_matrix((self.cost[self.fidx], self.fidx, self.fptr), shape=(n, n))

    @staticmethod
    def _csr(a: np.ndarray, b: np.ndarray, n: int) -> tuple[np.ndarray, np.ndarray]:
        order = np.argsort(a, kind="stable")
        ptr = np.zeros(n + 1, dtype=np.int64)
        np.cumsum(np.bincount(a, minlength=n), out=ptr[1:])
        itype = np.int32 if ptr[-1] < 2**31 else np.int64
        return ptr.astype(itype), b[order].astype(itype)

    def csr_bytes(self) -> int:
        """Uint32 offsets + targets for one direction (the browser's adj.*.bin before gzip)."""
        return 4 * (self.n + 1) + 4 * self.m


def gather(ptr: np.ndarray, idx: np.ndarray, frontier: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """All out-neighbours of `frontier` (concatenated CSR rows) and, aligned, the node each came from."""
    starts = ptr[frontier].astype(np.int64)
    lens = ptr[frontier + 1].astype(np.int64) - starts
    tot = int(lens.sum())
    if tot == 0:
        return idx[:0], frontier[:0]
    offs = np.repeat(starts - (np.cumsum(lens) - lens), lens) + np.arange(tot)
    return idx[offs], np.repeat(frontier, lens)


def cone_numpy(ptr: np.ndarray, idx: np.ndarray, s: int, n: int, want_mask: bool = False):
    """Level-synchronous BFS from s. Returns (cone size excluding s, edges scanned, depth[, mask])."""
    seen = np.zeros(n, dtype=bool)
    seen[s] = True
    frontier = np.array([s], dtype=np.int64)
    size = scanned = depth = 0
    while frontier.size:
        nb, _ = gather(ptr, idx, frontier)
        scanned += nb.size
        nb = nb[~seen[nb]]
        if nb.size == 0:
            break
        nb = np.unique(nb)
        seen[nb] = True
        size += nb.size
        depth += 1
        frontier = nb.astype(np.int64)
    return (size, scanned, depth, seen) if want_mask else (size, scanned, depth)


def route_bibfs(g: Graph, s: int, t: int):
    """Bidirectional BFS, expanding whole levels of the side with fewer edges to scan. Returns
    (path or None, edges scanned)."""
    n = g.n
    dist = [np.full(n, -1, dtype=np.int32), np.full(n, -1, dtype=np.int32)]
    par = [np.full(n, -1, dtype=np.int64), np.full(n, -1, dtype=np.int64)]
    dist[0][s] = dist[1][t] = 0
    fr = [np.array([s], dtype=np.int64), np.array([t], dtype=np.int64)]
    adj = [(g.fptr, g.fidx), (g.rptr, g.ridx)]
    level = [0, 0]
    scanned = 0
    while fr[0].size and fr[1].size:
        work = [int((adj[k][0][fr[k] + 1] - adj[k][0][fr[k]]).sum()) for k in (0, 1)]
        k = 0 if work[0] <= work[1] else 1
        nb, frm = gather(*adj[k], fr[k])
        scanned += nb.size
        new = dist[k][nb] < 0
        nb, frm = nb[new], frm[new]
        if nb.size == 0:
            fr[k] = nb.astype(np.int64)
            break
        nb, first = np.unique(nb, return_index=True)
        level[k] += 1
        dist[k][nb] = level[k]
        par[k][nb] = frm[first]
        fr[k] = nb.astype(np.int64)
        other = dist[1 - k][nb]
        hit = other >= 0
        if hit.any():
            cand = nb[hit]
            x = int(cand[np.argmin(other[hit])])
            return _join(par, x, x, s, t), scanned
    return None, scanned


def _join(par: list[np.ndarray], a: int, b: int, s: int, t: int) -> list[int]:
    """s → … → a (forward parents), then b → … → t (backward parents); a == b or a→b is an edge."""
    left = [a]
    while left[-1] != s:
        left.append(int(par[0][left[-1]]))
    right = [b] if b != a else []
    node = b
    while node != t:
        node = int(par[1][node])
        right.append(node)
    return left[::-1] + right


def is_path(g: Graph, path: list[int] | None, s: int, t: int) -> bool:
    """path runs from s to t along edges of g (CSR rows are sorted)."""
    if not path or path[0] != s or path[-1] != t:
        return False
    for a, b in zip(path, path[1:]):
        row = g.fidx[g.fptr[a]:g.fptr[a + 1]]
        j = int(np.searchsorted(row, b))
        if j >= row.size or row[j] != b:
            return False
    return True


def route_bidijkstra(g: Graph, s: int, t: int, budget: int = 0):
    """Bidirectional Dijkstra with the standard stopping rule (top_f + top_b ≥ best), expanding the
    side with the smaller queue. Returns (cost, path or None, nodes settled, edges scanned, over_budget)."""
    n = g.n
    dist = [np.full(n, np.inf), np.full(n, np.inf)]
    par = [np.full(n, -1, dtype=np.int64), np.full(n, -1, dtype=np.int64)]
    done = [np.zeros(n, dtype=bool), np.zeros(n, dtype=bool)]
    dist[0][s] = dist[1][t] = 0.0
    heaps: list[list[tuple[float, int]]] = [[(0.0, s)], [(0.0, t)]]
    best, meet = math.inf, None
    settled = scanned = 0
    cost = g.cost
    while heaps[0] and heaps[1]:
        if heaps[0][0][0] + heaps[1][0][0] >= best:
            break
        k = 0 if len(heaps[0]) <= len(heaps[1]) else 1
        d, u = heapq.heappop(heaps[k])
        if done[k][u]:
            continue
        done[k][u] = True
        settled += 1
        if budget and settled > budget:
            return math.inf, None, settled, scanned, True
        if k == 0:  # u → v costs cost[v]
            nb = g.fidx[g.fptr[u]:g.fptr[u + 1]]
            nd = d + cost[nb]
        else:       # v → u costs cost[u]
            nb = g.ridx[g.rptr[u]:g.rptr[u + 1]]
            nd = np.full(nb.size, d + cost[u])
        scanned += nb.size
        if nb.size == 0:
            continue
        better = nd < dist[k][nb]
        if better.any():
            nb2, nd2 = nb[better], nd[better]
            dist[k][nb2] = nd2
            par[k][nb2] = u
            push = heaps[k]
            for v, dv in zip(nb2.tolist(), nd2.tolist()):
                heapq.heappush(push, (dv, v))
        through = nd + dist[1 - k][nb]
        j = int(np.argmin(through))
        if through[j] < best:
            best = float(through[j])
            v = int(nb[j])
            meet = (u, v) if k == 0 else (v, u)
    if meet is None:
        return math.inf, None, settled, scanned, False
    return best, _join(par, meet[0], meet[1], s, t), settled, scanned, False


def sample_nodes(g: Graph, k: int, rng: np.random.Generator) -> tuple[list[int], dict[int, str]]:
    """k nodes: k/8 with the highest in-degree, k/8 with the highest out-degree, the rest uniform."""
    if k >= g.n:
        return list(range(g.n)), {}
    k_top = max(1, k // 8)
    tags: dict[int, str] = {}
    for v in np.argsort(-g.indeg, kind="stable")[:k_top].tolist():
        tags.setdefault(v, "top in-degree")
    for v in np.argsort(-g.outdeg, kind="stable")[:k_top].tolist():
        tags.setdefault(v, "top out-degree")
    out = list(tags)
    for v in rng.permutation(g.n).tolist():
        if len(out) >= k:
            break
        if v not in tags:
            out.append(v)
    return out, tags


def bench_lens(g: Graph, nodes: list[int], tags: dict[int, str], n_routes: int, budget: int,
               seed: int, names: list[str] | None) -> dict:
    res: dict = {"edges": g.m, "max_indeg": int(g.indeg.max(initial=0)), "max_outdeg": int(g.outdeg.max(initial=0)),
                 "csr_bytes_per_direction": g.csr_bytes()}
    # warm-up (page in the arrays)
    cone_numpy(g.fptr, g.fidx, nodes[0], g.n)
    breadth_first_order(g.F, nodes[0], directed=True, return_predecessors=False)
    cones: dict = {}
    anc_sizes: dict[int, int] = {}
    for direction, (ptr, idx, mat) in {"ancestors": (g.fptr, g.fidx, g.F),
                                       "descendants": (g.rptr, g.ridx, g.R)}.items():
        t_np, t_sc, sizes, scanned, depths, top, uniform = [], [], [], [], [], [], []
        mismatch = 0
        for v in nodes:
            t0 = time.perf_counter()
            size, sc, depth = cone_numpy(ptr, idx, v, g.n)
            t_np.append(ms_since(t0))
            t0 = time.perf_counter()
            order = breadth_first_order(mat, v, directed=True, return_predecessors=False)
            t_sc.append(ms_since(t0))
            mismatch += int(order.size - 1 != size)
            sizes.append(size)
            scanned.append(sc)
            depths.append(depth)
            if direction == "ancestors":
                anc_sizes[v] = size
            if v not in tags:
                uniform.append(len(t_np) - 1)
            else:
                top.append({"node": names[v] if names else v, "tag": tags[v], "size": size,
                            "ms_numpy": round(t_np[-1], 3), "ms_scipy": round(t_sc[-1], 3)})
        cones[direction] = {"ms_numpy": stats(t_np), "ms_scipy": stats(t_sc), "size": stats(sizes),
                            "edges_scanned": stats(scanned), "depth": stats(depths),
                            "uniform_sources": {"ms_numpy": stats([t_np[i] for i in uniform]),
                                                "ms_scipy": stats([t_sc[i] for i in uniform]),
                                                "size": stats([sizes[i] for i in uniform])},
                            "engine_mismatches": mismatch,
                            "largest": sorted(top, key=lambda e: -e["size"])[:5]}
    res["cones"] = cones

    # route pairs: 2/3 with a path by construction (target = random ancestor), 1/3 uniform
    rng = np.random.default_rng(seed + 1)
    pairs: list[tuple[int, int, str]] = []
    n_reach = (2 * n_routes + 2) // 3
    for v in [v for v in nodes if v not in tags and anc_sizes.get(v, 0) >= 10]:
        if len(pairs) >= n_reach:
            break
        *_, mask = cone_numpy(g.fptr, g.fidx, v, g.n, want_mask=True)
        mask[v] = False
        pairs.append((v, int(rng.choice(np.flatnonzero(mask))), "ancestor"))
    while len(pairs) < n_routes and g.n > 1:
        s, t = (int(x) for x in rng.choice(g.n, size=2, replace=False))
        pairs.append((s, t, "random"))
    rows = []
    for s, t, how in pairs:
        t0 = time.perf_counter()
        path_b, scanned_b = route_bibfs(g, s, t)
        ms_b = ms_since(t0)
        t0 = time.perf_counter()
        cost_d, path_d, settled, scanned_d, over = route_bidijkstra(g, s, t, budget)
        ms_d = ms_since(t0)
        t0 = time.perf_counter()
        ref = dijkstra(g.FW, directed=True, indices=s)
        ms_s = ms_since(t0)
        hops_ref = dijkstra(g.F, directed=True, indices=s, unweighted=True)[t]
        ok = True
        if not over:
            ok = math.isclose(cost_d, ref[t], rel_tol=1e-9) if math.isfinite(ref[t]) else not math.isfinite(cost_d)
        hops_b = len(path_b) - 1 if path_b else math.inf
        ok &= hops_b == hops_ref
        if path_b:
            ok &= is_path(g, path_b, s, t)
        if path_d:
            ok &= is_path(g, path_d, s, t) and math.isclose(float(g.cost[path_d[1:]].sum()), cost_d, rel_tol=1e-9)
        rows.append({"src": s, "dst": t, "how": how, "path": path_b is not None,
                     "hops": hops_b if path_b else None, "weighted_hops": len(path_d) - 1 if path_d else None,
                     "cost": cost_d if math.isfinite(cost_d) else None,
                     "ms_bibfs": ms_b, "ms_bidijkstra": ms_d, "ms_scipy_dijkstra": ms_s,
                     "scanned_bibfs": scanned_b, "settled_bidijkstra": settled, "scanned_bidijkstra": scanned_d,
                     "over_budget": over, "verified": bool(ok), "route": path_d or path_b})
    routes: dict = {"pairs": len(rows), "with_path": sum(r["path"] for r in rows),
                    "unverified": sum(not r["verified"] for r in rows),
                    "over_budget": sum(r["over_budget"] for r in rows)}
    for label, sel in [("all", rows), ("path", [r for r in rows if r["path"]]),
                       ("no_path", [r for r in rows if not r["path"]])]:
        routes[label] = {"n": len(sel),
                         "ms_bibfs": stats([r["ms_bibfs"] for r in sel]),
                         "ms_bidijkstra": stats([r["ms_bidijkstra"] for r in sel]),
                         "ms_scipy_dijkstra": stats([r["ms_scipy_dijkstra"] for r in sel]),
                         "scanned_bibfs": stats([r["scanned_bibfs"] for r in sel]),
                         "settled_bidijkstra": stats([r["settled_bidijkstra"] for r in sel]),
                         "scanned_bidijkstra": stats([r["scanned_bidijkstra"] for r in sel]),
                         "hops": stats([r["hops"] for r in sel if r["hops"] is not None]),
                         "weighted_hops": stats([r["weighted_hops"] for r in sel if r["weighted_hops"] is not None])}
    examples = []
    for r in [r for r in rows if r["path"]][:3]:
        route = r["route"]
        examples.append({"src": names[r["src"]] if names else r["src"], "dst": names[r["dst"]] if names else r["dst"],
                         "hops": r["hops"], "route": [names[v] if names else v for v in route]})
    routes["examples"] = examples
    routes["rows"] = [{k: v for k, v in r.items() if k != "route"} for r in rows]
    res["routes"] = routes
    return res


def fmt3(st: dict, key_digits: int = 1) -> str:
    if not st.get("n"):
        return "n/a"
    return " / ".join(f"{st[k]:,.{key_digits}f}" for k in ("p50", "p95", "max"))


def fmt_int3(st: dict) -> str:
    if not st.get("n"):
        return "n/a"
    return " / ".join(f"{st[k]:,.0f}" for k in ("p50", "p95", "max"))


def to_markdown(out: dict) -> str:
    gph = out["graph"]
    L = ["## Graph benchmark: cones and routes", "",
         f"`{out['raw']}`: {gph['nodes']:,} nodes, {gph['edges']:,} edges; load {gph['load_ms']:,.0f} ms, "
         f"CSR build {gph['csr_ms']:,.0f} ms. Python {out['env']['python']}, numpy {out['env']['numpy']}, "
         f"scipy {out['env']['scipy']} on {out['env']['machine']} ({out['env']['cpus']} CPUs). "
         f"{out['params']['cones']} cone sources ({out['params']['top_degree_sources']} of them top in/out-degree), "
         f"{out['params']['routes']} route pairs, seed {out['params']['seed']}. "
         f"Values are p50 / p95 / max. PLAN.md target: cone p95 < 150 ms in the browser worker.", "",
         "| Lens | Edges | Cone | Size | Edges scanned | numpy BFS ms | scipy BFS ms | p95 ms, uniform sources only (numpy / scipy) |",
         "|---|---|---|---|---|---|---|---|"]
    for lens, r in out["lenses"].items():
        for direction, c in r["cones"].items():
            u = c["uniform_sources"]
            up95 = (f"{u['ms_numpy']['p95']:,.1f} / {u['ms_scipy']['p95']:,.2f}" if u["ms_numpy"].get("n") else "n/a")
            L.append(f"| {lens} | {r['edges']:,} | {direction} | {fmt_int3(c['size'])} | {fmt_int3(c['edges_scanned'])} | "
                     f"{fmt3(c['ms_numpy'])} | {fmt3(c['ms_scipy'], 2)} | {up95} |")
    L += ["", "| Lens | Pairs (with path) | Hops | Bidir. BFS ms | Bidir. Dijkstra ms | settled | scipy Dijkstra ms |",
          "|---|---|---|---|---|---|---|"]
    for lens, r in out["lenses"].items():
        rt = r["routes"]
        for label in ("path", "no_path"):
            s = rt[label]
            if not s["n"]:
                continue
            L.append(f"| {lens} ({label.replace('_', ' ')}) | {s['n']} of {rt['pairs']} | {fmt_int3(s['hops'])} | "
                     f"{fmt3(s['ms_bibfs'])} | {fmt3(s['ms_bidijkstra'])} | {fmt_int3(s['settled_bidijkstra'])} | "
                     f"{fmt3(s['ms_scipy_dijkstra'])} |")
    problems = [(lens, r["routes"]["unverified"], sum(c["engine_mismatches"] for c in r["cones"].values()))
                for lens, r in out["lenses"].items()]
    L += ["", "Cross-checks (cone sizes numpy vs scipy; route hops and Dijkstra costs vs scipy): "
          + ", ".join(f"{lens}: {cm} cone / {ru} route mismatches" for lens, ru, cm in problems) + "."]
    lens = "nohubs" if "nohubs" in out["lenses"] else next(iter(out["lenses"]), None)
    if lens and out["lenses"][lens]["routes"]["examples"]:
        L += ["", f"Example Dijkstra routes ({lens} lens; each step uses the next):"]
        for e in out["lenses"][lens]["routes"]["examples"]:
            L.append(f"- {len(e['route']) - 1} steps (fewest possible: {e['hops']}): "
                     + " → ".join(f"`{x}`" for x in e["route"]))
    L.append("")
    return "\n".join(L)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--raw", type=Path, required=True, help="atlas-extract output directory (edges.tsv, nodes.jsonl)")
    ap.add_argument("--out", type=Path, required=True, help="directory for bench.json and bench.md")
    ap.add_argument("--cones", type=int, default=200, help="number of cone sources (default 200)")
    ap.add_argument("--routes", type=int, default=30, help="number of route pairs per lens (default 30)")
    ap.add_argument("--lens", default=",".join(LENSES), help=f"comma-separated subset of {','.join(LENSES)}")
    ap.add_argument("--route-budget", type=int, default=0,
                    help="node budget (settled nodes) for bidirectional Dijkstra; 0 = unlimited (default)")
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    lenses = [x.strip() for x in args.lens.split(",") if x.strip()]
    if bad := [x for x in lenses if x not in LENSES]:
        ap.error(f"unknown lens {bad}; choose from {LENSES}")
    args.out.mkdir(parents=True, exist_ok=True)

    unit_path = args.raw / "unit.json"
    nodes_path = args.raw / "nodes.jsonl"
    # unit.json is written last: without it the output is partial (e.g. an extraction killed while
    # writing), and nodes.jsonl / edges.tsv may be cut at different points
    if not unit_path.is_file():
        raise SystemExit(f"bench_graph: no unit.json in {args.raw}: the extraction did not complete; "
                         f"not benchmarking partial output")
    t0 = time.perf_counter()
    e = load_edges(args.raw / "edges.tsv")
    load_ms = ms_since(t0)
    names = load_names(nodes_path) if nodes_path.is_file() else None
    n = len(names) if names is not None else json.loads(unit_path.read_text())["counts"]["nodes"]
    if n == 0 or e.shape[0] == 0:
        raise SystemExit(f"{args.raw}: empty graph")
    if (hi := int(e[:, :2].max())) >= n or int(e[:, :2].min()) < 0:
        raise SystemExit(f"bench_graph: edges.tsv refers to node id {hi} but there are {n} nodes "
                         f"(inconsistent or partial output in {args.raw})")
    src, dst, side = e[:, 0], e[:, 1], e[:, 2]
    del e

    t0 = time.perf_counter()
    g_all = Graph(src, dst, n)
    csr_ms = ms_since(t0)
    n_hubs = max(1, math.ceil(HUB_SHARE * n))
    hubs = np.argsort(-g_all.indeg, kind="stable")[:n_hubs]
    is_hub = np.zeros(n, dtype=bool)
    is_hub[hubs] = True
    hub_edge_share = float(g_all.indeg[hubs].sum() / g_all.m)
    rng = np.random.default_rng(args.seed)
    nodes, tags = sample_nodes(g_all, args.cones, rng)

    out: dict = {
        "schema": "atlas-bench/1",
        "raw": str(args.raw),
        "graph": {"nodes": n, "edges": int(src.size), "load_ms": load_ms, "csr_ms": csr_ms,
                  "hubs": n_hubs, "hub_edge_share": hub_edge_share,
                  "hub_sample": [names[h] for h in hubs[:10].tolist()] if names else hubs[:10].tolist()},
        "env": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
                "machine": f"{platform.system()} {platform.machine()}", "cpus": os.cpu_count()},
        "params": {"cones": len(nodes), "top_degree_sources": len(tags), "routes": args.routes, "seed": args.seed,
                   "route_budget": args.route_budget, "weight": "cost(u->v) = 1/ln(2 + indeg(v))",
                   "hub_share": HUB_SHARE},
        "lenses": {},
    }
    for lens in lenses:
        t0 = time.perf_counter()
        if lens == "all":
            g = g_all
        else:
            keep = (side & 1).astype(bool) if lens == "type" else ~is_hub[dst]
            g = Graph(src[keep], dst[keep], n)
        print(f"[bench] lens {lens}: {g.m:,} edges", file=sys.stderr)
        out["lenses"][lens] = bench_lens(g, nodes, tags, args.routes, args.route_budget, args.seed, names)
        out["lenses"][lens]["seconds"] = ms_since(t0) / 1e3
    md = to_markdown(out)
    (args.out / "bench.json").write_text(json.dumps(out, indent=1))
    (args.out / "bench.md").write_text(md)
    print(md)
    if step_summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(step_summary, "a") as f:
            f.write(md + "\n")
    bad = sum(r["routes"]["unverified"] + sum(c["engine_mismatches"] for c in r["cones"].values())
              for r in out["lenses"].values())
    if bad:
        print(f"[bench] {bad} cross-check mismatches", file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
