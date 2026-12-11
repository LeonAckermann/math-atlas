#!/usr/bin/env python3
"""Checks for atlas-raw/1 extractor output (PLAN.md §4). Standard library only: CI runs it bare.

    rawcheck.py invariants OUT          structural invariants of one output directory: unique
                                        kernel names, valid and sorted edge endpoints, every
                                        constant in members.tsv exactly once, ids dense and in
                                        module order, counts in unit.json/summary.json agree
                                        with the files, every edge and every fold stays inside
                                        the source module's transitive imports, ...
    rawcheck.py same OUT_A OUT_B        determinism: the same files, all byte-identical except
                                        unit.json, which must be equal after dropping the
                                        run-dependent fields (timing_ms, peak_rss_mb,
                                        slowest.by_ms and the per-entry `ms` of slowest.by_subterms)
    rawcheck.py golden OUT GOLDEN       unit.json matches a golden counts file (see golden_compare)
    rawcheck.py golden OUT GOLDEN --update   rewrite GOLDEN from OUT (keeps its "_note")
    rawcheck.py golden OUT --toolchain-file extractor/lean-toolchain --golden-dir DIR
                                        pick DIR/core-counts.<toolchain>.json; if it does not exist,
                                        warn (GitHub annotation), print the counts, and succeed
                                        (with --require: fail instead; CI uses this, so a toolchain
                                        bump needs a new golden file)

Exit status: 0 ok, 1 check failed (including missing output files: the run did not complete),
2 usage / unreadable input (OUT is not a directory, a JSON file cannot be read or parsed).
"""
from __future__ import annotations

import argparse
import difflib
import json
import os
import sys
from pathlib import Path

RAW_FILES = ["unit.json", "modules.jsonl", "nodes.jsonl", "edges.tsv", "members.tsv", "summary.json"]
STALE_FILES = ["edges.jsonl", "transparent.txt"]  # M0 outputs; v1 deletes them
NODE_KEYS = ["i", "name", "display_name", "kind", "m", "range", "sel", "has_doc", "n_members",
             "fl", "dep", "parents"]
OPTIONAL_NODE_KEYS = {"display_name", "parents"}
FLAG_KEYS = ["simp", "private", "meta", "instance", "prop_instance", "class", "structure",
             "uses_sorry"]
KINDS = {"instance", "theorem", "axiom", "opaque", "quot", "def", "class", "structure",
         "inductive", "constructor", "recursor"}
ROLES = ["self", "ctor", "companion", "projection", "aux", "alias", "transparent"]
MODULE_KEYS = ["i", "name", "pkg", "n_const", "doc_title", "imports"]
UNIT_KEYS = {"schema", "package", "repo", "rev", "tag", "extractor_sha", "deps", "toolchain",
             "roots", "olean_level", "edges_mode", "subterm_cap", "max_depth", "counts",
             "timing_ms", "peak_rss_mb", "memo", "sanity", "slowest"}
COUNT_KEYS = {"modules", "constants", "nodes", "transparent", "edges", "axioms", "roles",
              "edges_side", "edges_pos", "capped_nodes", "capped_transparent", "uses_sorry",
              "struct_parents", "modules_with_title", "fold_cycles", "dangling", "tsv_escaped",
              "repeated_const_entries"}
SIDE_NAMES = {1: "type", 2: "value", 3: "both"}
POS_NAMES = {0: "explicit", 1: "implicit", 2: "inst_implicit", 3: "other"}
# unit.json keys compared by golden_compare at top level; every other key is a unit.json count
GOLDEN_TOP_KEYS = ("toolchain", "roots", "olean_level", "edges_mode")


class CheckFailed(Exception):
    pass


class InputError(Exception):
    """Unreadable input: exit status 2."""


class Report:
    """Collects failures; prints at most `limit` per check so a systematic bug stays readable."""

    def __init__(self, label: str, limit: int = 8):
        self.label = label
        self.limit = limit
        self.failures: list[str] = []
        self._per_key: dict[str, int] = {}
        self.n_checks = 0

    def check(self, ok: bool, key: str, msg: str = "") -> bool:
        self.n_checks += 1
        if ok:
            return True
        n = self._per_key.get(key, 0) + 1
        self._per_key[key] = n
        if n <= self.limit:
            self.failures.append(f"{key}: {msg}" if msg else key)
        elif n == self.limit + 1:
            self.failures.append(f"{key}: ... (further failures of this check suppressed)")
        return False

    def finish(self) -> bool:
        if self.failures:
            print(f"FAIL {self.label}: {len(self.failures)} problem(s)")
            for f in self.failures:
                print(f"  - {f}")
            return False
        print(f"ok   {self.label} ({self.n_checks} checks)")
        return True


# ---------------------------------------------------------------- loading

def load_json(path: Path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError) as e:
        raise InputError(f"cannot read {path}: {e}")


def load_jsonl(path: Path) -> list:
    out = []
    with open(path, encoding="utf-8", newline="") as f:
        for ln, line in enumerate(f, 1):
            if not line.endswith("\n"):
                raise CheckFailed(f"{path.name}:{ln}: missing final LF")
            try:
                out.append(json.loads(line, object_pairs_hook=_ordered_pairs))
            except ValueError as e:
                raise CheckFailed(f"{path.name}:{ln}: invalid JSON: {e}")
    return out


class _KeyOrder(dict):
    """dict that remembers its keys' order as written (json already keeps it; this is explicit)."""


def _ordered_pairs(pairs):
    d = _KeyOrder(pairs)
    d.key_order = [k for k, _ in pairs]  # type: ignore[attr-defined]
    if len(d.key_order) != len(d):  # type: ignore[attr-defined]
        d.duplicate_keys = True  # type: ignore[attr-defined]
    return d


def load_members(path: Path) -> list[list[str]]:
    rows = []
    with open(path, encoding="utf-8", newline="") as f:
        for ln, line in enumerate(f, 1):
            if not line.endswith("\n") or line.endswith("\r\n"):
                raise CheckFailed(f"{path.name}:{ln}: line must end in LF")
            rows.append(line[:-1].split("\t"))
    return rows


def iter_edges(path: Path):
    """Yields (src, dst, side, pos) as ints; raises CheckFailed on a malformed row."""
    with open(path, encoding="ascii", newline="") as f:
        for ln, line in enumerate(f, 1):
            parts = line.rstrip("\n").split("\t")
            if len(parts) != 4 or not line.endswith("\n"):
                raise CheckFailed(f"edges.tsv:{ln}: expected 4 TAB-separated columns + LF: {line!r}")
            try:
                yield ln, int(parts[0]), int(parts[1]), int(parts[2]), int(parts[3])
            except ValueError:
                raise CheckFailed(f"edges.tsv:{ln}: non-integer column: {line!r}")


class Raw:
    """One atlas-raw/1 output directory, fully loaded except edges.tsv (streamed)."""

    def __init__(self, out: Path):
        self.dir = Path(out)
        if not self.dir.is_dir():
            raise InputError(f"{out} is not a directory")
        missing = [f for f in RAW_FILES if not (self.dir / f).is_file()]
        if missing:
            why = ("unit.json is written last: without it the run did not complete" if "unit.json" in missing
                   else "the output directory is incomplete")
            raise CheckFailed(f"{out}: missing {', '.join(missing)} ({why})")
        self.unit = load_json(self.dir / "unit.json")
        self.summary = load_json(self.dir / "summary.json")
        self.modules = load_jsonl(self.dir / "modules.jsonl")
        self.nodes = load_jsonl(self.dir / "nodes.jsonl")
        self.members = load_members(self.dir / "members.tsv")
        self.edges_path = self.dir / "edges.tsv"
        self.node_names = [n.get("name") for n in self.nodes]
        self.node_id = {name: i for i, name in enumerate(self.node_names)}
        self.module_names = [m.get("name") for m in self.modules]
        self.module_id = {name: i for i, name in enumerate(self.module_names)}
        self.member = {r[0]: r for r in self.members if r}

    def edges(self):
        for _, s, t, side, pos in iter_edges(self.edges_path):
            yield s, t, side, pos


# ---------------------------------------------------------------- invariants

def code_points(s: str) -> int:
    return len(s)  # Python str length counts code points


def import_closures(modules: list) -> list[int]:
    """Transitive import closure of every module as a bitset (Python int over module ids; each
    module contains itself). Memoised DFS, so it does not rely on the ids being in import order."""
    n = len(modules)
    deps = [[imp[0] for imp in m.get("imports", []) if isinstance(imp, list) and imp
             and isinstance(imp[0], int) and 0 <= imp[0] < n] for m in modules]
    clo: list[int | None] = [None] * n
    for root in range(n):
        if clo[root] is not None:
            continue
        stack = [(root, 0)]
        clo[root] = 0  # provisional (import cycles cannot occur, but stay finite)
        while stack:
            i, k = stack.pop()
            if k < len(deps[i]):
                stack.append((i, k + 1))
                j = deps[i][k]
                if clo[j] is None:
                    clo[j] = 0
                    stack.append((j, 0))
            else:
                b = 1 << i
                for j in deps[i]:
                    b |= clo[j] or 0
                clo[i] = b
    return [c or 0 for c in clo]


def check_invariants(raw: Raw, rep: Report) -> None:
    d = raw.dir
    for f in RAW_FILES:
        rep.check((d / f).is_file(), "files.present", f"{f} missing")
    for f in STALE_FILES:
        rep.check(not (d / f).exists(), "files.no_stale_m0", f"stale M0 file {f} present")

    u = raw.unit
    rep.check(u.get("schema") == "atlas-raw/1", "unit.schema", repr(u.get("schema")))
    rep.check(UNIT_KEYS <= set(u), "unit.keys", f"missing {sorted(UNIT_KEYS - set(u))}")
    counts = u.get("counts", {})
    rep.check(COUNT_KEYS <= set(counts), "unit.counts.keys", f"missing {sorted(COUNT_KEYS - set(counts))}")
    for k in ("package", "repo", "rev", "tag", "extractor_sha"):
        rep.check(u.get(k) is None or isinstance(u.get(k), str), "unit.meta_types", f"{k}={u.get(k)!r}")
    deps = u.get("deps")
    rep.check(isinstance(deps, list) and all(
        isinstance(x, dict) and sorted(x) == ["name", "rev", "url"] and isinstance(x["name"], str)
        and all(x[k] is None or isinstance(x[k], str) for k in ("url", "rev")) for x in deps),
        "unit.deps", repr(deps)[:200])
    rep.check(u.get("olean_level") in ("private", "exported", "server"), "unit.olean_level", repr(u.get("olean_level")))
    rep.check(u.get("edges_mode") in ("all", "type"), "unit.edges_mode", repr(u.get("edges_mode")))
    for k in ("subterm_cap", "max_depth"):
        rep.check(isinstance(u.get(k), int) and u.get(k) >= 0, f"unit.{k}", repr(u.get(k)))
    tm = u.get("timing_ms", {})
    rep.check(isinstance(tm, dict) and sorted(tm) == ["extract", "import", "write"]
              and all(isinstance(v, int) and v >= 0 for v in tm.values()), "unit.timing_ms", repr(tm))
    rep.check(u.get("peak_rss_mb") is None or (isinstance(u.get("peak_rss_mb"), int) and u["peak_rss_mb"] > 0),
              "unit.peak_rss_mb", repr(u.get("peak_rss_mb")))
    roots = u.get("roots")
    rep.check(isinstance(roots, list) and roots and all(r in raw.module_id for r in roots),
              "unit.roots", f"{roots!r} must be non-empty module names of this run")

    # modules.jsonl
    n_mod = len(raw.modules)
    rep.check(len(set(raw.module_names)) == n_mod, "modules.unique_names")
    for i, m in enumerate(raw.modules):
        rep.check(getattr(m, "key_order", None) == MODULE_KEYS, "modules.key_order", f"module {i}: {getattr(m, 'key_order', None)}")
        rep.check(m.get("i") == i, "modules.dense_ids", f"line {i + 1} has i={m.get('i')}")
        name = m.get("name", "")
        rep.check(m.get("pkg") == name.split(".")[0], "modules.pkg", f"{name}: pkg={m.get('pkg')!r}")
        rep.check(isinstance(m.get("n_const"), int) and m["n_const"] >= 0, "modules.n_const", name)
        t = m.get("doc_title")
        rep.check(t is None or (isinstance(t, str) and t.strip() == t and t != "" and "\n" not in t
                                and "  " not in t and code_points(t) <= 120),
                  "modules.doc_title_shape", f"{name}: {t!r}")
        imps = m.get("imports", [])
        seen = set()
        for imp in imps:
            ok = (isinstance(imp, list) and len(imp) == 3 and isinstance(imp[0], int)
                  and isinstance(imp[1], bool) and isinstance(imp[2], bool))
            rep.check(ok, "modules.import_shape", f"{name}: {imp!r}")
            if not ok:
                continue
            rep.check(0 <= imp[0] < n_mod and imp[0] != i, "modules.import_valid", f"{name}: {imp!r}")
            # at the private level env.header.moduleNames is in import order (a module's imports come
            # first); at ATLAS_LEVEL=exported non-public imports load later or not at all
            if u.get("olean_level") == "private":
                rep.check(imp[0] < i, "modules.import_order", f"{name} imports module id {imp[0]} (own id {i})")
            rep.check(tuple(imp) not in seen, "modules.import_unique", f"{name}: duplicate {imp!r}")
            seen.add(tuple(imp))
        if u.get("olean_level") == "exported":
            rep.check(t is None, "modules.doc_title_exported_null", f"{name}: {t!r} at ATLAS_LEVEL=exported")

    # nodes.jsonl
    n_nodes = len(raw.nodes)
    rep.check(len(raw.node_id) == n_nodes, "nodes.unique_kernel_names",
              f"{n_nodes - len(raw.node_id)} duplicate name(s)")
    prev_m = 0
    n_sorry = n_parents = 0
    for i, n in enumerate(raw.nodes):
        name = n.get("name")
        ko = getattr(n, "key_order", [])
        rep.check(ko == [k for k in NODE_KEYS if k in n] and set(NODE_KEYS) - OPTIONAL_NODE_KEYS <= set(n),
                  "nodes.key_order", f"{name}: {ko}")
        rep.check(n.get("i") == i, "nodes.dense_ids", f"line {i + 1} has i={n.get('i')}")
        rep.check(isinstance(name, str) and name != "", "nodes.name", repr(name))
        mi = n.get("m")
        rep.check(isinstance(mi, int) and 0 <= mi < n_mod, "nodes.m_valid", f"{name}: m={mi}")
        if isinstance(mi, int):
            rep.check(mi >= prev_m, "nodes.module_order", f"{name}: m={mi} after m={prev_m}")
            prev_m = max(prev_m, mi)
        private = isinstance(name, str) and name.startswith("_private.")
        fl = n.get("fl", {})
        rep.check(getattr(fl, "key_order", None) == FLAG_KEYS and all(isinstance(fl[k], bool) for k in FLAG_KEYS),
                  "nodes.fl_shape", f"{name}: {dict(fl)}")
        if not isinstance(fl, dict) or set(fl) != set(FLAG_KEYS):
            continue
        rep.check(fl["private"] == private, "nodes.fl_private", f"{name}: private={fl['private']}")
        if "display_name" in n:
            dn = n["display_name"]
            rep.check(private and isinstance(dn, str) and dn != name and not dn.startswith("_private."),
                      "nodes.display_name", f"{name}: display_name={dn!r}")
        else:
            rep.check(not private, "nodes.display_name_missing", f"private {name} has no display_name")
        kind = n.get("kind")
        rep.check(kind in KINDS, "nodes.kind", f"{name}: {kind!r}")
        rep.check((kind == "instance") == fl["instance"], "nodes.kind_instance", f"{name}: kind={kind} instance={fl['instance']}")
        rep.check(not fl["prop_instance"] or fl["instance"], "nodes.prop_instance_implies_instance", name)
        if kind != "instance":
            rep.check((kind == "class") == fl["class"], "nodes.kind_class", f"{name}: kind={kind} class={fl['class']}")
            if kind == "structure":
                rep.check(fl["structure"], "nodes.kind_structure", name)
        rng, sel = n.get("range"), n.get("sel")
        rep.check((rng is None) == (sel is None), "nodes.range_sel_null_together", name)
        if rng is not None:
            ok = (isinstance(rng, list) and len(rng) == 4 and all(isinstance(x, int) for x in rng)
                  and isinstance(sel, list) and len(sel) == 2 and all(isinstance(x, int) for x in sel))
            rep.check(ok, "nodes.range_shape", f"{name}: {rng} {sel}")
            if ok:
                rep.check(rng[0] >= 1 and rng[1] >= 0 and (rng[0], rng[1]) <= (rng[2], rng[3]),
                          "nodes.range_order", f"{name}: {rng}")
                rep.check((rng[0], rng[1]) <= (sel[0], sel[1]) <= (rng[2], rng[3]),
                          "nodes.sel_in_range", f"{name}: range={rng} sel={sel}")
        rep.check(isinstance(n.get("has_doc"), bool), "nodes.has_doc", name)
        rep.check(isinstance(n.get("n_members"), int) and n["n_members"] >= 1, "nodes.n_members_pos", name)
        dep = n.get("dep")
        rep.check(dep is None or (isinstance(dep, dict) and list(dep) == ["to", "since"]
                                  and all(dep[k] is None or isinstance(dep[k], str) for k in dep)),
                  "nodes.dep_shape", f"{name}: {dep!r}")
        if fl["structure"]:
            ps = n.get("parents")
            ok = isinstance(ps, list) and all(isinstance(p, int) and 0 <= p < n_nodes and p != i for p in ps)
            rep.check(ok and len(set(ps)) == len(ps), "nodes.parents", f"{name}: {ps!r}")
            if ok:
                n_parents += len(ps)
        else:
            rep.check("parents" not in n, "nodes.parents_only_structures", name)
        n_sorry += fl["uses_sorry"]

    # Import closures. At the private level every module's imports are loaded, so a declaration can
    # only use constants of modules it imports (transitively); edges and folds must respect that. At
    # ATLAS_LEVEL=exported non-public imports are not loaded and their entries are dropped.
    closure_checked = u.get("olean_level") == "private"
    clo = import_closures(raw.modules) if closure_checked else []
    node_mod = [n.get("m") if isinstance(n.get("m"), int) and 0 <= n.get("m") < n_mod else -1 for n in raw.nodes]

    def visible(src_mod: int, dst_mod: int) -> bool:
        return src_mod == dst_mod or src_mod < 0 or dst_mod < 0 or bool((clo[src_mod] >> dst_mod) & 1)

    # members.tsv
    n_mem = len(raw.members)
    seen_names: set[str] = set()
    n_members_of = [0] * n_nodes
    role_counts = {r: 0 for r in ROLES}
    mod_counts = [0] * n_mod
    prev_m = 0
    for ln, r in enumerate(raw.members, 1):
        if not rep.check(len(r) == 6, "members.six_columns", f"line {ln}: {r!r}"):
            continue
        name, rep_s, role, rule, unsafe, m_s = r
        rep.check(name not in seen_names, "members.constant_once", f"{name} listed twice")
        seen_names.add(name)
        rep.check(name != "" and "\\t" not in name and "\\n" not in name, "members.name", f"line {ln}: {name!r}")
        rep.check(role in role_counts, "members.role", f"{name}: {role!r}")
        rep.check(rule != "", "members.rule_nonempty", name)
        rep.check(unsafe in ("unsafe", ""), "members.unsafe", f"{name}: {unsafe!r}")
        try:
            ri, mi = int(rep_s), int(m_s)
        except ValueError:
            rep.check(False, "members.int_columns", f"{name}: {rep_s!r} {m_s!r}")
            continue
        rep.check(0 <= mi < n_mod, "members.m_valid", f"{name}: m={mi}")
        rep.check(mi >= prev_m, "members.module_order", f"{name}: m={mi} after m={prev_m}")
        prev_m = max(prev_m, mi)
        if 0 <= mi < n_mod:
            mod_counts[mi] += 1
        role_counts[role] = role_counts.get(role, 0) + 1
        if role == "transparent":
            rep.check(ri == -1, "members.transparent_rep", f"{name}: rep_i={ri}")
            rep.check(name not in raw.node_id, "members.transparent_not_node", name)
            continue
        if not rep.check(0 <= ri < n_nodes, "members.rep_valid", f"{name}: rep_i={ri}"):
            continue
        n_members_of[ri] += 1
        if role == "self":
            rep.check(raw.node_names[ri] == name, "members.self_is_own_node",
                      f"{name}: role self but rep_i={ri} ({raw.node_names[ri]})")
            rep.check(raw.nodes[ri].get("m") == mi, "members.self_module",
                      f"{name}: members m={mi}, nodes m={raw.nodes[ri].get('m')}")
        else:
            rep.check(name not in raw.node_id, "members.folded_not_node", f"{name}: role {role} but also a node")
            if closure_checked and 0 <= mi < n_mod:
                ok = visible(mi, node_mod[ri])
                rep.check(ok, "members.rep_imported", "" if ok else
                          f"{name} (module {raw.module_names[mi]}) folds into {raw.node_names[ri]} of module "
                          f"{raw.module_names[node_mod[ri]]}, which it does not import")
    for i, n in enumerate(raw.nodes):
        rep.check(n.get("name") in raw.member and raw.member[n["name"]][2:3] == ["self"],
                  "members.every_node_self", f"node {n.get('name')} has no self row")
        rep.check(n.get("n_members") == n_members_of[i], "nodes.n_members",
                  f"{n.get('name')}: n_members={n.get('n_members')} but {n_members_of[i]} member rows")
    for i, m in enumerate(raw.modules):
        rep.check(m.get("n_const") == mod_counts[i], "modules.n_const",
                  f"{m.get('name')}: n_const={m.get('n_const')} but {mod_counts[i]} member rows")

    # edges.tsv
    n_edges = 0
    side_counts = {k: 0 for k in SIDE_NAMES}
    pos_counts = {k: 0 for k in POS_NAMES}
    prev = (-1, -1)
    type_only = u.get("edges_mode") == "type"
    try:
        for ln, s, t, side, pos in iter_edges(raw.edges_path):
            n_edges += 1
            rep.check((s, t) > prev, "edges.sorted_unique", f"line {ln}: ({s},{t}) after {prev}")
            prev = (s, t)
            rep.check(0 <= s < n_nodes and 0 <= t < n_nodes, "edges.endpoints_valid", f"line {ln}: {s} -> {t} (nodes={n_nodes})")
            rep.check(s != t, "edges.no_self_loops", f"line {ln}: {s}")
            if closure_checked and 0 <= s < n_nodes and 0 <= t < n_nodes:
                ok = visible(node_mod[s], node_mod[t])
                rep.check(ok, "edges.dst_imported", "" if ok else
                          f"line {ln}: {raw.node_names[s]} ({raw.module_names[node_mod[s]]}) -> {raw.node_names[t]} "
                          f"({raw.module_names[node_mod[t]]}): the source module does not import the target's")
            rep.check(side in SIDE_NAMES, "edges.side", f"line {ln}: side={side}")
            rep.check(pos in POS_NAMES, "edges.pos", f"line {ln}: pos={pos}")
            if type_only:
                rep.check(side == 1, "edges.type_mode_side", f"line {ln}: side={side} with edges_mode=type")
            side_counts[side] = side_counts.get(side, 0) + 1
            pos_counts[pos] = pos_counts.get(pos, 0) + 1
    except CheckFailed as e:
        rep.check(False, "edges.format", str(e))

    # counts agree with the files
    def eq(key, got, exp):
        rep.check(got == exp, f"counts.{key}", f"unit.json says {got!r}, files give {exp!r}")
    eq("modules", counts.get("modules"), n_mod)
    eq("constants", counts.get("constants"), n_mem)
    eq("nodes", counts.get("nodes"), n_nodes)
    eq("transparent", counts.get("transparent"), role_counts["transparent"])
    eq("edges", counts.get("edges"), n_edges)
    eq("roles", counts.get("roles"), role_counts)
    eq("edges_side", counts.get("edges_side"), {SIDE_NAMES[k]: v for k, v in side_counts.items()})
    eq("edges_pos", counts.get("edges_pos"), {POS_NAMES[k]: v for k, v in pos_counts.items()})
    eq("uses_sorry", counts.get("uses_sorry"), n_sorry)
    eq("struct_parents", counts.get("struct_parents"), n_parents)
    eq("modules_with_title", counts.get("modules_with_title"),
       sum(1 for m in raw.modules if m.get("doc_title") is not None))
    for k in ("fold_cycles", "dangling", "tsv_escaped"):
        rep.check(counts.get(k) == 0, f"counts.{k}_zero", f"{k}={counts.get(k)}")
    if counts.get("capped_nodes") == 0 and counts.get("capped_transparent") == 0:
        rep.check(pos_counts[3] == 0, "edges.pos3_only_when_capped", f"{pos_counts[3]} pos=3 edges but nothing capped")
    memo = u.get("memo", {})
    rep.check(memo.get("node_ids") == n_nodes, "unit.memo.node_ids", f"{memo.get('node_ids')} vs {n_nodes} nodes")
    san = u.get("sanity", {})
    rep.check(san.get("n_value_less_theorems") == counts.get("axioms"), "unit.sanity.n_value_less_theorems")
    # the value-less-theorem check applies only when value edges are extracted (ATLAS_EDGES=all)
    rep.check(san.get("checked") == (u.get("edges_mode") == "all"), "unit.sanity.checked", repr(san))
    rep.check(san.get("ok") == (not san.get("checked") or counts.get("axioms", 0) <= san.get("threshold", -1)),
              "unit.sanity.ok", repr(san))
    sl = u.get("slowest", {})
    for key, field in (("by_ms", "ms"), ("by_subterms", "subterms")):
        arr = sl.get(key)
        ok = isinstance(arr, list) and len(arr) <= 20 and all(
            isinstance(x, dict) and sorted(x) == ["capped", "ms", "name", "subterms"] for x in arr)
        rep.check(ok, f"unit.slowest.{key}.shape", repr(arr)[:200])
        if ok:
            vals = [x[field] for x in arr]
            rep.check(vals == sorted(vals, reverse=True), f"unit.slowest.{key}.sorted", repr(vals))
            rep.check(all(x["name"] in raw.node_id for x in arr), f"unit.slowest.{key}.names_are_nodes")
            rep.check(len(arr) == min(20, n_nodes), f"unit.slowest.{key}.size", f"{len(arr)} entries")
    s = raw.summary
    for k in ("modules", "constants", "transparent", "nodes", "edges", "axioms"):
        rep.check(s.get(k) == counts.get(k), "summary.matches_unit", f"{k}: summary {s.get(k)} vs unit {counts.get(k)}")
    rep.check(s.get("lean_version") == u.get("toolchain") and s.get("roots") == u.get("roots")
              and s.get("olean_level") == u.get("olean_level"), "summary.meta_matches_unit")


# ---------------------------------------------------------------- determinism

def normalise_unit(u: dict) -> dict:
    """unit.json without the fields that legitimately differ between two runs of the same input."""
    u = json.loads(json.dumps(u))
    u.pop("timing_ms", None)
    u.pop("peak_rss_mb", None)
    sl = u.get("slowest")
    if isinstance(sl, dict):
        sl.pop("by_ms", None)
        for x in sl.get("by_subterms", []) or []:
            if isinstance(x, dict):
                x.pop("ms", None)
    return u


def check_same(a: Path, b: Path, rep: Report) -> None:
    fa = sorted(p.name for p in a.iterdir() if p.is_file())
    fb = sorted(p.name for p in b.iterdir() if p.is_file())
    rep.check(fa == fb, "same.file_set", f"{fa} vs {fb}")
    for f in sorted(set(fa) & set(fb)):
        if f == "unit.json":
            ua, ub = (normalise_unit(load_json(x / f)) for x in (a, b))
            if not rep.check(ua == ub, "same.unit_json", "differs after dropping run-dependent fields"):
                ta = json.dumps(ua, indent=1, sort_keys=True).splitlines()
                tb = json.dumps(ub, indent=1, sort_keys=True).splitlines()
                for line in list(difflib.unified_diff(ta, tb, str(a / f), str(b / f), lineterm=""))[:40]:
                    print("    " + line)
        else:
            rep.check(_same_bytes(a / f, b / f), "same.bytes", f"{f} differs between runs")


def _same_bytes(p: Path, q: Path) -> bool:
    if p.stat().st_size != q.stat().st_size:
        return False
    with open(p, "rb") as f, open(q, "rb") as g:
        while True:
            x, y = f.read(1 << 20), g.read(1 << 20)
            if x != y:
                return False
            if not x:
                return True


# ---------------------------------------------------------------- golden counts

GOLDEN_COUNT_ORDER = ["modules", "constants", "nodes", "transparent", "edges", "axioms", "edges_side",
                      "edges_pos", "roles", "uses_sorry", "struct_parents", "modules_with_title",
                      "repeated_const_entries", "capped_nodes", "capped_transparent", "fold_cycles",
                      "dangling", "tsv_escaped"]
GOLDEN_SUBKEY_ORDER = {"edges_side": list(SIDE_NAMES.values()), "edges_pos": list(POS_NAMES.values()),
                       "roles": ROLES}


def golden_from_unit(u: dict, note: str) -> dict:
    """A golden counts file for this run (all of unit.json `counts`, in a readable key order)."""
    g = {"_note": note}
    for k in GOLDEN_TOP_KEYS:
        g[k] = u.get(k)
    counts = u.get("counts", {})
    for k in GOLDEN_COUNT_ORDER + sorted(set(counts) - set(GOLDEN_COUNT_ORDER)):
        if k not in counts:
            continue
        v = counts[k]
        if isinstance(v, dict):
            order = GOLDEN_SUBKEY_ORDER.get(k, [])
            v = {sk: v[sk] for sk in order + sorted(set(v) - set(order)) if sk in v}
        g[k] = v
    return g


def golden_compare(u: dict, golden: dict, rep: Report) -> None:
    """Keys of `golden` starting with "_" are comments. toolchain/roots/olean_level/edges_mode are
    compared with unit.json's top level, every other key with unit.json `counts` (nested objects
    such as edges_side are compared per sub-key)."""
    counts = u.get("counts", {})
    for k, exp in golden.items():
        if k.startswith("_"):
            continue
        got = u.get(k) if k in GOLDEN_TOP_KEYS else counts.get(k)
        if isinstance(exp, dict) and isinstance(got, dict):
            for sk, sv in exp.items():
                gv = got.get(sk)
                rep.check(gv == sv, f"golden.{k}.{sk}", f"expected {sv}, got {gv}" + _delta(sv, gv))
            extra = sorted(set(got) - set(exp))
            rep.check(not extra, f"golden.{k}.extra_keys", f"not in golden: {extra}")
        else:
            rep.check(got == exp, f"golden.{k}", f"expected {exp!r}, got {got!r}" + _delta(exp, got))


def _delta(exp, got) -> str:
    if isinstance(exp, int) and isinstance(got, int) and not isinstance(exp, bool):
        return f" ({got - exp:+d})"
    return ""


def gh_annotation(kind: str, msg: str) -> None:
    if os.environ.get("GITHUB_ACTIONS") == "true":
        print(f"::{kind}::{msg}")


# ---------------------------------------------------------------- CLI

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("invariants", help="structural invariants of one output dir")
    p.add_argument("out", type=Path)
    p = sub.add_parser("same", help="two runs are identical (modulo unit.json run fields)")
    p.add_argument("a", type=Path)
    p.add_argument("b", type=Path)
    p = sub.add_parser("golden", help="compare unit.json counts with a golden file")
    p.add_argument("out", type=Path)
    p.add_argument("golden", type=Path, nargs="?")
    p.add_argument("--toolchain-file", type=Path, help="lean-toolchain; selects core-counts.<toolchain>.json")
    p.add_argument("--golden-dir", type=Path, help="directory of core-counts.<toolchain>.json files")
    p.add_argument("--update", action="store_true", help="rewrite the golden file from OUT")
    p.add_argument("--require", action="store_true",
                   help="fail (exit 1) if the golden file does not exist instead of only warning (CI)")
    args = ap.parse_args(argv)

    try:
        if args.cmd == "invariants":
            rep = Report(f"invariants {args.out}")
            check_invariants(Raw(args.out), rep)
            return 0 if rep.finish() else 1
        if args.cmd == "same":
            for d in (args.a, args.b):
                if not d.is_dir():
                    raise InputError(f"{d} is not a directory")
            rep = Report(f"determinism {args.a} == {args.b}")
            check_same(args.a, args.b, rep)
            return 0 if rep.finish() else 1
        if args.cmd == "golden":
            golden = args.golden
            if golden is None:
                if not (args.toolchain_file and args.golden_dir):
                    ap.error("golden: give GOLDEN or --toolchain-file and --golden-dir")
                try:
                    tc = args.toolchain_file.read_text().strip().split(":")[-1]
                except OSError as e:
                    raise InputError(f"cannot read {args.toolchain_file}: {e}")
                golden = args.golden_dir / f"core-counts.{tc}.json"
            u = load_json(args.out / "unit.json")
            if args.update:
                note = load_json(golden).get("_note", "") if golden.exists() else ""
                golden.write_text(json.dumps(golden_from_unit(u, note), indent=1) + "\n")
                print(f"wrote {golden}")
                return 0
            if not golden.exists():
                msg = f"no golden counts {golden}; create it with: rawcheck.py golden {args.out} {golden} --update"
                print(("FAIL " if args.require else "WARNING: ") + msg)
                gh_annotation("error" if args.require else "warning", msg)
                print(json.dumps(u.get("counts"), indent=1))
                return 1 if args.require else 0
            rep = Report(f"golden {golden.name} vs {args.out}")
            golden_compare(u, load_json(golden), rep)
            ok = rep.finish()
            if not ok:
                gh_annotation("error", f"counts differ from {golden}; if the change is intended, regenerate with "
                                       f"rawcheck.py golden OUT {golden} --update and explain it in _note")
            return 0 if ok else 1
    except CheckFailed as e:
        print(f"FAIL {e}")
        return 1
    except InputError as e:
        print(f"rawcheck: {e}", file=sys.stderr)
        return 2
    return 2


if __name__ == "__main__":
    sys.exit(main())
