#!/usr/bin/env python3
"""Where does the axiom of choice enter? Blame paths and high-leverage re-proving targets.

Input: the output of analysis/choice/constdump (consts.tsv, cedges.tsv, modules.txt), a constant-level
dependency graph that follows exactly the rules of Lean's `#print axioms` (Lean.CollectAxioms).

1. classical  = constants from which `Classical.choice` is reachable (what `#print axioms` lists).
2. essential  = the theorem's statement mentions choice-built DATA (reachable from choice through
                non-theorem constants only; Lean abstracts proofs inside definitions into `_proof_N`
                theorems, so this separates data from proofs). Otherwise choice only enters through
                proofs somewhere: classical reasoning that is removable in principle when the
                propositions involved are decidable.
3. candidates = theorems whose statement does not depend on choice at all (only the proof does).
4. dominators of the reversed graph rooted at `Classical.choice`: L dominates T iff every route by which
   choice reaches T passes through L, so re-proving L without any classical input makes T choice-free.
   gain(L) = number of human-written theorems (under --roots) that L dominates.

    python3 blame.py --dump DUMP --out OUT --roots Mathlib [--lean-header "import Mathlib"]

Writes OUT/report.md, OUT/summary.json, OUT/targets.tsv, OUT/origins.tsv, and a validation sample
OUT/Check.lean + OUT/sample.json for check_axioms.py.
"""
from __future__ import annotations

import argparse
import collections
import json
import random
import re
import time
from pathlib import Path

import igraph as ig
import numpy as np

# Generated lemmas that Lean's isInternalDetail does not catch (validated on Lean core against the atlas
# extractor's fold roles: 47,521 human-written theorems either way).
GEN_LAST = re.compile(r"^(eq_\d+|eq_def|eq_unfold|induct|induct_unfolding|mutual_induct|fun_cases|"
                      r"fun_cases_unfolding|congr_simp|hcongr_\d+|congr_eq_\d+)$")
GEN_UNDER_CTOR = {"inj", "injEq", "sizeOf_spec"}
GEN_UNDER_IND = {"brecOn", "below", "binductionOn", "recOn", "casesOn", "ctorIdx", "noConfusionType", "sizeOf_spec"}
LOGIC = {"Not", "And", "Or", "Iff", "Exists", "Eq", "False", "True", "Nonempty", "Decidable"}
GATE_EXTRA = ("Nonempty.some", "Exists.choose", "Exists.choose_spec")


def family(n: str) -> str:
    if n.startswith(("Classical.propDecidable", "Classical.dec", "Classical.typeDecidable")):
        return "decidability"
    if n.startswith(("Classical.choose", "Classical.indefiniteDescription", "Classical.epsilon", "Classical.choice",
                     "Classical.inhabited", "Classical.arbitrary", "Classical.ofNonempty", "Nonempty.some", "Exists.choose")):
        return "witness choice"
    return "excluded middle"


def bfs(starts, off, adj, allow=None):
    """Vectorised BFS over a CSR graph; returns (seen mask, one parent per reached node)."""
    n = off.size - 1
    seen = np.zeros(n, bool); parent = np.full(n, -1, np.int64)
    frontier = np.asarray(starts, np.int64); seen[frontier] = True
    while frontier.size:
        cnt = off[frontier + 1] - off[frontier]
        tot = int(cnt.sum())
        if tot == 0:
            break
        base = np.repeat(off[frontier] - (np.cumsum(cnt) - cnt), cnt)
        nb = adj[np.arange(tot) + base]; par = np.repeat(frontier, cnt)
        keep = ~seen[nb] if allow is None else (~seen[nb] & allow[nb])
        nb, par = nb[keep], par[keep]
        nb, first = np.unique(nb, return_index=True)
        seen[nb] = True; parent[nb] = par[first]; frontier = nb
    return seen, parent


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dump", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--roots", nargs="+", default=["Mathlib"], help="module roots whose theorems are counted")
    ap.add_argument("--lean-header", default="import Mathlib")
    ap.add_argument("--sample", type=int, default=150, help="per class, for the #print axioms check")
    ap.add_argument("--top", type=int, default=40)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    t0 = time.time()

    names, kind, cmod, human_flag = [], [], [], []
    with (a.dump / "consts.tsv").open() as f:
        for line in f:
            _i, n, k, m, _u, h = line.rstrip("\n").split("\t")
            names.append(n); kind.append(k); cmod.append(int(m)); human_flag.append(h == "1")
    mods = (a.dump / "modules.txt").read_text().split("\n")
    N = len(names); idx = {n: i for i, n in enumerate(names)}
    kind = np.array(kind); cmod = np.array(cmod)
    E = np.loadtxt(a.dump / "cedges.tsv", dtype=np.int64, ndmin=2)
    src, dst, side = E[:, 0], E[:, 1], E[:, 2].astype(np.int8); del E
    print(f"loaded {N:,} constants, {src.size:,} edges in {time.time() - t0:.0f}s", flush=True)

    def generated(n: str) -> bool:
        p, _, last = n.rpartition(".")
        if GEN_LAST.match(last):
            return True
        pk = kind[idx[p]] if p in idx else None
        return (pk == "ctor" and last in GEN_UNDER_CTOR) or (pk == "induct" and last in GEN_UNDER_IND)

    root_of = np.array([m.split(".")[0] for m in mods])
    in_roots = np.isin(root_of[cmod], a.roots)
    human = np.array(human_flag) & np.array([not generated(n) for n in names])
    thm = (kind == "thm") & human
    rthm = thm & in_roots

    def area(i: int) -> str:
        parts = mods[cmod[i]].split(".")
        return parts[1] if parts[0] in a.roots and len(parts) > 2 else parts[0]

    # CSR of users: for each v, the constants that use v
    order = np.argsort(dst, kind="stable")
    u_adj = src[order]
    u_off = np.zeros(N + 1, np.int64); np.add.at(u_off, dst + 1, 1); u_off = np.cumsum(u_off)
    choice = idx["Classical.choice"]
    inC, parent = bfs([choice], u_off, u_adj)
    isthm = kind == "thm"
    dataC, dparent = bfs([choice], u_off, u_adj, allow=~isthm)
    tmask = (side & 1) == 1
    stmt = np.zeros(N, bool); stmt[np.unique(src[tmask & inC[dst]])] = True
    essential = np.zeros(N, bool); essential[np.unique(src[tmask & dataC[dst]])] = True
    proof_only = inC & ~stmt
    print(f"classical sets in {time.time() - t0:.0f}s", flush=True)

    gate = np.zeros(N, bool)
    gate[[i for i, n in enumerate(names) if n.startswith("Classical.") or n in GATE_EXTRA]] = True
    # direct entry families (a theorem's own _proof_N/match helpers count as the theorem)
    direct = collections.defaultdict(set)
    gm = gate[dst] & inC[src]
    for s_, d_ in zip(src[gm].tolist(), dst[gm].tolist()):
        direct[s_].add(family(names[d_]))
    for c in np.flatnonzero(inC & ~human & ~gate):
        if c in direct:
            p = names[c]
            while "." in p and (p not in idx or not human[idx[p]]):
                p = p.rpartition(".")[0]
            if p in idx:
                direct[idx[p]] |= direct[c]

    # pure-logic statements (only connectives in the type) that need choice are classical principles
    tdeps = collections.defaultdict(set)
    tm2 = tmask & thm[src] & proof_only[src]
    for s_, d_ in zip(src[tm2].tolist(), dst[tm2].tolist()):
        tdeps[s_].add(names[d_])
    principle = lambda c: bool(tdeps.get(c)) and tdeps[c] <= LOGIC or not tdeps.get(c)

    # dominator tree on the reversed graph restricted to the classical set
    Cl = np.flatnonzero(inC); loc = np.full(N, -1, np.int64); loc[Cl] = np.arange(Cl.size)
    mm = inC[src] & inC[dst]
    g = ig.Graph(n=int(Cl.size), edges=np.column_stack([loc[dst[mm]], loc[src[mm]]]), directed=True)
    idom = g.dominator(int(loc[choice]), mode="out")
    del g
    kids = collections.defaultdict(list)
    for v, p in enumerate(idom):
        if v != loc[choice] and p is not None and p >= 0:
            kids[int(p)].append(v)
    sub = np.zeros(Cl.size, np.int64)
    stack = [(int(loc[choice]), 0)]
    while stack:
        v, s = stack.pop()
        if s == 0:
            stack.append((v, 1)); stack.extend((c, 0) for c in kids[v])
        else:
            sub[v] = int(rthm[Cl[v]]) + sum(int(sub[c]) for c in kids[v])
    print(f"dominators in {time.time() - t0:.0f}s", flush=True)

    def path(c: int, par=parent, k: int = 8) -> str:
        out = []
        while c != -1 and len(out) < k:
            out.append(names[c]); c = int(par[c])
        return " -> ".join(out) + (" -> ..." if c != -1 else "")

    def entry(c: int) -> str:
        fams = sorted(direct.get(c, ()))
        return " + ".join(fams) if fams else "inherited"

    cands = [v for v in range(Cl.size) if thm[Cl[v]] and proof_only[Cl[v]] and not gate[Cl[v]]]
    cands.sort(key=lambda v: (-int(sub[v]), names[Cl[v]]))
    gain = lambda v: int(sub[v]) - int(rthm[Cl[v]])

    # origins of essential classicality: first human-written definition above the gateway on the data path
    origin = collections.Counter()
    ess_r = np.flatnonzero(essential & rthm & inC)
    first_dep = {}
    tm3 = tmask & dataC[dst] & essential[src] & rthm[src]
    for s_, d_ in zip(src[tm3].tolist(), dst[tm3].tolist()):
        first_dep.setdefault(s_, d_)
    memo: dict[int, int] = {}                 # constant -> nearest-to-choice human constant on its data path (-1: none)
    def origin_of(c: int) -> int:
        chain = []
        while c != -1 and not gate[c] and c not in memo:
            chain.append(c); c = int(dparent[c])
        best = memo.get(c, -1) if c != -1 and not gate[c] else -1
        for x in reversed(chain):               # walk back up from the gateway end
            if human[x] and best == -1:
                best = x
            memo[x] = best
        return best
    for t in ess_r.tolist():
        o = origin_of(first_dep.get(t, -1)) if t in first_dep else -1
        origin[names[o] if o != -1 else "(direct Classical.* use)"] += 1

    # ---------------------------------------------------------------- report
    R = rthm.sum(); RC = (rthm & inC).sum()
    by_area = collections.defaultdict(lambda: collections.Counter())
    for t in np.flatnonzero(rthm).tolist():
        c = by_area[area(t)]
        c["thm"] += 1
        if inC[t]:
            c["classical"] += 1
            c["essential" if essential[t] else "proofs"] += 1
            if proof_only[t]:
                c["proof_only"] += 1
    best_in_area = {}
    for v in cands:
        ar = area(Cl[v])
        if gain(v) > 0 and ar not in best_in_area:
            best_in_area[ar] = v
    tops = [v for v in cands if gain(v) > 0]
    main_list = [v for v in tops if not principle(Cl[v])][: a.top]
    principles = [v for v in tops if principle(Cl[v])][:10]
    branch = sorted(kids[int(loc[choice])], key=lambda v: -int(sub[v]))[:10]
    entry_mix = collections.Counter(entry(t) for t in np.flatnonzero(rthm & proof_only).tolist())
    gains = np.array([gain(v) for v in cands]) if cands else np.zeros(0)

    L = [f"# Where does choice enter? ({', '.join(a.roots)})", ""]
    L += ["| | theorems | share |", "|---|---|---|",
          f"| human-written theorems | {R:,} | |",
          f"| depend on `Classical.choice` | {RC:,} | {RC / max(R, 1):.1%} |",
          f"| statement mentions choice-built data (essential as stated) | {(essential & rthm & inC).sum():,} | {(essential & rthm & inC).sum() / max(RC, 1):.1%} of classical |",
          f"| choice only inside proofs somewhere | {(rthm & inC & ~essential).sum():,} | {(rthm & inC & ~essential).sum() / max(RC, 1):.1%} of classical |",
          f"| statement choice-free, proof not (re-proving candidates) | {(rthm & proof_only).sum():,} | |", ""]
    L += ["## Branch points directly under `Classical.choice`", "", "| theorems below | constant |", "|---|---|"]
    L += [f"| {int(sub[v]):,} | `{names[Cl[v]]}` |" for v in branch]
    L += ["", "## How choice enters theorems whose statement is choice-free", "", "| theorems | direct entry |", "|---|---|"]
    L += [f"| {c:,} | {k} |" for k, c in entry_mix.most_common()]
    L += ["", f"## Highest-leverage targets (top {len(main_list)})", "",
          "Re-prove this one theorem without any classical input and `gain` more theorems become choice-free.", "",
          "| gain | theorem | module | own entry | how choice reaches it |", "|---|---|---|---|---|"]
    L += [f"| {gain(v):,} | `{names[Cl[v]]}` | {mods[cmod[Cl[v]]]} | {entry(Cl[v])} | {path(Cl[v], k=6)} |" for v in main_list]
    L += ["", f"Candidates: {len(cands):,}; gain 0 for {(gains == 0).mean() if gains.size else 0:.0%}; "
          f"gain >= 10: {(gains >= 10).sum()}; >= 100: {(gains >= 100).sum()}; >= 1000: {(gains >= 1000).sum()}.", ""]
    if principles:
        L += ["## Pure-logic statements with high gain (likely classical principles, not re-provable)", "",
              "| gain | theorem |", "|---|---|"] + [f"| {gain(v):,} | `{names[Cl[v]]}` |" for v in principles] + [""]
    L += ["## By area", "", "| area | theorems | classical | essential | only in proofs | top target (gain) |", "|---|---|---|---|---|---|"]
    for ar, c in sorted(by_area.items(), key=lambda x: -x[1]["thm"]):
        v = best_in_area.get(ar)
        tt = f"`{names[Cl[v]]}` ({gain(v):,})" if v is not None else ""
        L.append(f"| {ar} | {c['thm']:,} | {c['classical'] / c['thm']:.0%} | {c['essential'] / c['thm']:.0%} | {c['proofs'] / c['thm']:.0%} | {tt} |")
    L += ["", "## Choice-built definitions behind essential statements", "", "| essential theorems | origin |", "|---|---|"]
    L += [f"| {c:,} | `{k}` |" for k, c in origin.most_common(20)]
    (a.out / "report.md").write_text("\n".join(L) + "\n")

    with (a.out / "targets.tsv").open("w") as f:
        f.write("gain\ttheorem\tmodule\tarea\town_entry\tlogic_principle\tpath\n")
        for v in tops:
            c = Cl[v]
            f.write(f"{gain(v)}\t{names[c]}\t{mods[cmod[c]]}\t{area(c)}\t{entry(c)}\t{int(principle(c))}\t{path(c, k=12)}\n")
    with (a.out / "origins.tsv").open("w") as f:
        f.write("essential_theorems\torigin\n")
        for k, c in origin.most_common():
            f.write(f"{c}\t{k}\n")
    summary = {"roots": a.roots, "constants": N, "edges": int(src.size), "theorems": int(R), "classical": int(RC),
               "essential": int((essential & rthm & inC).sum()), "proof_only": int((rthm & proof_only).sum()),
               "candidates": len(cands), "gain_ge_100": int((gains >= 100).sum()),
               "branch_points": {names[Cl[v]]: int(sub[v]) for v in branch},
               "top": [{"theorem": names[Cl[v]], "gain": gain(v), "module": mods[cmod[Cl[v]]]} for v in main_list[:20]],
               "seconds": round(time.time() - t0, 1)}
    (a.out / "summary.json").write_text(json.dumps(summary, indent=1))

    # validation sample: every component quoted with «» (skip private and numeric components)
    random.seed(20261210)
    ok = lambda n: not n.startswith("_private") and "«" not in n and "»" not in n and all(c and not c.isdigit() for c in n.split("."))
    pick = lambda mk: random.sample(sorted(names[i] for i in np.flatnonzero(mk & rthm) if ok(names[i])), a.sample)
    sample = {"classical": pick(inC), "free": pick(~inC)}
    lines = a.lean_header.split("\\n")
    with (a.out / "Check.lean").open("w") as f:
        f.write("\n".join(lines) + "\n")
        for n in sample["classical"] + sample["free"]:
            f.write("#print axioms " + ".".join(f"«{c}»" for c in n.split(".")) + "\n")
    (a.out / "sample.json").write_text(json.dumps({"header_lines": len(lines), **sample}, indent=1))
    print("\n".join(L[:12]))
    print(f"done in {time.time() - t0:.0f}s -> {a.out}")


if __name__ == "__main__":
    main()
