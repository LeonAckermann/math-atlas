#!/usr/bin/env python3
"""Report on one `atlas-extract` run (atlas-raw/1): measurements, the M1 and M0 acceptance checks
of PLAN.md §11, format-integrity checks, and the exact name-set reconciliation with Mathlib's
`api.jsonl`.

Inputs:
  --raw DIR      extractor output: unit.json, modules.jsonl, nodes.jsonl, edges.tsv, members.tsv
  --meta DIR     optional spike metadata: info.env (written by spike.yml) and time.txt
                 (GNU `time -v` or BSD `time -l` output of the extractor run)
  --api FILE     optional Mathlib api.jsonl (or the older decls.txt) for the same commit
  --api-roots    module roots whose public constants are compared with --api (default: Mathlib)
  --tarball FILE optional raw.tar.zst to size when info.env has no RAW_TAR_ZST_BYTES

Writes report.md and metrics.json to --out (and appends report.md to $GITHUB_STEP_SUMMARY).
Exit 1 if the run is incomplete (no unit.json: it is written last) or not atlas-raw/1; with
--strict also if any check fails (on GitHub Actions each failed check is also posted as an
::error:: annotation). Standard library only, so it runs on a bare CI runner:

    python3 scripts/raw_report.py --raw raw --meta meta --api ig/api.jsonl --out report
"""
from __future__ import annotations

import argparse
import collections
import json
import os
import re
import sys
from pathlib import Path

SCHEMA = "atlas-raw/1"

THRESHOLDS = {
    # M1 acceptance (PLAN.md §11)
    "extract_seconds_max": 10 * 60,          # import + extraction on the runner
    "peak_rss_bytes_max": 12 * 10**9,        # "12 GB": decimal units, like the tarball limit
    "tarball_bytes_max": 150 * 10**6,        # raw.tar.zst
    # M0 checks that still apply (the M0 RSS limit of 13 GB is superseded by M1's 12 GB)
    "job_seconds_max": 60 * 60,
    "free_disk_bytes_min": 1 * 1024**3,
    "axioms_max": 1000,                      # 12 on Lean core; 83,615 when proof bodies are missing
    "value_edge_share_min": 0.30,            # side 2|3: 0.96 on Lean core, 0.24 with ATLAS_LEVEL=exported
    # ours, not PLAN's: positions must be exact for >= 99% of nodes and of memoised transparent
    # constants, else raise ATLAS_SUBTERM_CAP/MAX_DEPTH
    "capped_node_share_max": 0.01,
}

ROLES = ["self", "ctor", "companion", "projection", "aux", "alias", "transparent"]
SIDES = {1: "type only", 2: "value only", 3: "both"}
POSITIONS = {0: "explicit", 1: "implicit", 2: "inst-implicit", 3: "other (cap fallback)"}
FLAGS = ["simp", "private", "meta", "instance", "prop_instance", "class", "structure", "uses_sorry"]


def _name_parts(s: str) -> list[tuple[str, bool]]:
    """Split a rendered Lean name into (component, is_numeric) pairs, honouring «» escapes."""
    parts, cur, quoted, i = [], "", False, 0
    while i < len(s):
        j = s.find("»", i) if s[i] == "«" else -1
        if j != -1:
            cur += s[i + 1:j]
            quoted = True
            i = j + 1
        elif s[i] == ".":
            parts.append((cur, not quoted and cur.isdigit()))
            cur, quoted = "", False
            i += 1
        else:
            cur += s[i]
            i += 1
    parts.append((cur, not quoted and cur.isdigit()))
    return parts


# Congruence lemmas Lean realizes on demand for reserved names (Lean.Meta.mkHCongr / congr_simp /
# match equation congruences). They attach to declarations from other packages (e.g. `Fin.mk.hcongr_3`),
# are stored in whichever module first needed them, and Mathlib's api.jsonl does not list them.
RESERVED_CONGR = re.compile(r"\.(hcongr_\d+|congr_simp|congr_eq_\d+)$")


def is_internal_detail(name: str) -> bool:
    """Port of Lean.Name.isInternalDetail (Lean/Data/Name.lean); matched Lean exactly on all of
    Init/Std/Lean (25,252 names) in review. Mathlib's api.jsonl excludes exactly these names."""
    *pre, (last, last_num) = _name_parts(name)
    if last_num or any(num or p.startswith("_") for p, num in pre):
        return True

    def matches_prefix(pfx: str) -> bool:
        return last.startswith(pfx) and all(c.isdigit() or c == "_" for c in last[len(pfx):])

    return last.startswith("_") or any(matches_prefix(p) for p in ("eq_", "match_", "proof_", "omega_"))


_PRIVATE = re.compile(r"^_private\..+?\.0\.(.+)$")


def user_name(kernel_name: str) -> str:
    """privateToUserName for display: `_private.<Module>.0.x` → `x`."""
    m = _PRIVATE.match(kernel_name)
    return m.group(1) if m else kernel_name


def parse_info_env(path: Path) -> dict[str, str]:
    info: dict[str, str] = {}
    if path.is_file():
        for line in path.read_text().splitlines():
            if "=" in line and not line.lstrip().startswith("#"):
                k, v = line.split("=", 1)
                info[k.strip()] = v.strip()
    return info


def parse_time(path: Path) -> dict[str, float]:
    """Parse GNU `time -v` (Linux) or BSD `time -l` (macOS) output."""
    out: dict[str, float] = {}
    if not path.is_file():
        return out
    text = path.read_text(errors="replace")
    if m := re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", text):
        out["peak_rss_bytes"] = int(m.group(1)) * 1024
    elif m := re.search(r"^\s*(\d+)\s+maximum resident set size", text, re.M):
        out["peak_rss_bytes"] = int(m.group(1))
    # GNU time prints h:mm:ss for runs of an hour or more, else m:ss.cc
    if m := re.search(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*(?:(\d+):)?(\d+):(\d+(?:\.\d+)?)", text):
        h, mi, s = m.group(1), m.group(2), m.group(3)
        out["extract_wall_seconds"] = (int(h) if h else 0) * 3600 + int(mi) * 60 + float(s)
    elif m := re.search(r"^\s*([\d.]+)\s+real", text, re.M):
        out["extract_wall_seconds"] = float(m.group(1))
    return out


def load_api(path: Path) -> dict[str, tuple[str, str]]:
    """Mathlib's declaration list from its CI `import-graph` artifact, either format:
    api.jsonl (since ~2026-11-12): header line, then {"k","m","n"} rows and {"mod"} module rows;
    decls.txt (older): one declaration name per line, no kinds."""
    api: dict[str, tuple[str, str]] = {}
    with path.open() as f:
        if path.suffix == ".txt":
            for line in f:
                if name := line.strip():
                    api[name] = ("?", "?")
            return api
        for line in f:
            d = json.loads(line)
            if "n" in d:
                api[d["n"]] = (d.get("k", "?"), d.get("m", "?"))
    return api


def fmt_bytes(b: float | None) -> str:
    return "n/a" if b is None else f"{b / 1024**3:.2f} GiB"


def fmt_gb(b: float | None) -> str:
    return "n/a" if b is None else f"{b / 10**9:.2f} GB ({b / 1024**3:.2f} GiB)"


def import_closures(modules: list[dict]) -> list[int]:
    """Transitive import closure of every module as a bitset (int over module ids, each module
    contains itself); memoised DFS, independent of the id order."""
    n = len(modules)
    deps = [[imp[0] for imp in m.get("imports", []) if 0 <= imp[0] < n] for m in modules]
    clo: list[int | None] = [None] * n
    for root in range(n):
        if clo[root] is not None:
            continue
        clo[root] = 0
        stack = [(root, 0)]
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


def fmt_mb(b: float | None) -> str:
    return "n/a" if b is None else f"{b / 10**6:.1f} MB ({b / 1024**2:.1f} MiB)"


def code(s: str) -> str:
    """Inline code for a markdown table cell."""
    s = s.replace("|", "\\|")
    return f"`` {s} ``" if "`" in s else f"`{s}`"


def pct(a: int, b: int) -> str:
    return f"{a / b:.1%}" if b else "n/a"


def fail_early(out: Path, title: str, msg: str, error: str) -> int:
    text = f"# {title}\n\n**{msg}**\n"
    (out / "report.md").write_text(text)
    (out / "metrics.json").write_text(json.dumps({"ok": False, "error": error}, indent=1))
    print(text)
    if step_summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(step_summary, "a") as f:
            f.write(text + "\n")
    return 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--raw", type=Path, required=True, help="atlas-extract output directory")
    ap.add_argument("--meta", type=Path, help="spike metadata directory (info.env, time.txt)")
    ap.add_argument("--api", type=Path, help="Mathlib api.jsonl (or older decls.txt) for the same commit")
    ap.add_argument("--api-roots", default="Mathlib",
                    help="comma-separated module roots compared with --api (default: Mathlib)")
    ap.add_argument("--tarball", type=Path, help="raw.tar.zst to size if info.env has no RAW_TAR_ZST_BYTES")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--strict", action="store_true", help="exit 1 if any check fails")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    info = parse_info_env(args.meta / "info.env") if args.meta else {}
    timing = parse_time(args.meta / "time.txt") if args.meta else {}
    title_ref = info.get("MATHLIB_REF", "")

    unit_path = args.raw / "unit.json"
    if not unit_path.is_file() and (args.raw / "edges.jsonl").is_file():
        return fail_early(args.out, "Extraction report", f"`{args.raw}` holds M0-format output (edges.jsonl, no "
                          f"unit.json); this report reads only {SCHEMA}.", "M0 format")
    if not unit_path.is_file():
        exit_code = info.get("EXTRACT_EXIT", "?")
        return fail_early(args.out, f"Extraction report {title_ref}".rstrip(),
                          f"No unit.json in `{args.raw}` (extractor exit code {exit_code}): the extract step failed "
                          f"or did not finish writing (unit.json is written last). See the job log and meta/time.txt.",
                          "no unit.json")
    unit = json.loads(unit_path.read_text())
    if unit.get("schema") != SCHEMA:
        return fail_early(args.out, "Extraction report", f"`{unit_path}` has schema {unit.get('schema')!r}, "
                          f"expected {SCHEMA!r} (M0 output is no longer supported).", "wrong schema")
    missing_files = [f for f in ("modules.jsonl", "nodes.jsonl", "edges.tsv", "members.tsv")
                     if not (args.raw / f).is_file()]
    if missing_files:
        return fail_early(args.out, "Extraction report", f"Missing {', '.join(missing_files)} in `{args.raw}`.",
                          "missing files")
    counts = unit.get("counts", {})

    # --- modules -------------------------------------------------------------------------------
    modules = [json.loads(line) for line in (args.raw / "modules.jsonl").open()]
    mod_pkg = [m["pkg"] for m in modules]
    n_const_sum = sum(m["n_const"] for m in modules)
    n_titled = sum(1 for m in modules if m.get("doc_title"))
    modules_by_root = collections.Counter(mod_pkg)
    module_ids_ok = all(m["i"] == i for i, m in enumerate(modules))

    # --- nodes ---------------------------------------------------------------------------------
    node_names: list[str] = []
    node_n_members: list[int] = []
    node_mod: list[int] = []
    seen_names: set[str] = set()
    dup_node_names: list[str] = []
    display_counts: collections.Counter = collections.Counter()
    kinds_by_root: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
    flag_counts: collections.Counter = collections.Counter()
    n_deprecated = n_doc = n_no_range = n_with_parents = theorems100 = 0
    node_ids_ok = True
    with (args.raw / "nodes.jsonl").open() as f:
        for idx, line in enumerate(f):
            d = json.loads(line)
            name = d["name"]
            node_ids_ok &= d["i"] == idx
            if name in seen_names:
                dup_node_names.append(name)
            seen_names.add(name)
            node_names.append(name)
            node_n_members.append(d["n_members"])
            node_mod.append(d["m"])
            display_counts[d.get("display_name", name)] += 1
            kinds_by_root[mod_pkg[d["m"]]][d["kind"]] += 1
            for k, v in d["fl"].items():
                if v:
                    flag_counts[k] += 1
            n_deprecated += d["dep"] is not None
            n_doc += d["has_doc"]
            n_no_range += d["range"] is None
            n_with_parents += bool(d.get("parents"))
            if user_name(name).startswith("Theorems100."):
                theorems100 += 1
    del seen_names
    n_nodes = len(node_names)
    display_collisions = sum(c for c in display_counts.values() if c > 1)
    del display_counts

    # --- edges (one pass; ~0.5 µs per line, so ~7 s on Mathlib) ---------------------------------
    # A declaration can only use constants of its own module or of modules it imports
    # (transitively). An edge whose target lies outside the source module's imports would come
    # from a helper folded across modules (M0/early v1: a hygienic builtin simproc of Lean.Meta
    # folded into `UInt8`) and pull unrelated code into cones. Checked at the private olean level
    # only: at ATLAS_LEVEL=exported non-public imports are not loaded and not recorded.
    closure_checked = unit.get("olean_level") == "private"
    clo = import_closures(modules) if closure_checked else []
    side_pos: collections.Counter = collections.Counter()
    outside_src: collections.Counter = collections.Counter()
    bad_ids = self_loops = unsorted = bad_lines = 0
    prev = -1
    with (args.raw / "edges.tsv").open() as f:
        for line in f:
            try:
                a_s, b_s, s, p = line.split("\t")
                a, b = int(a_s), int(b_s)
            except ValueError:
                bad_lines += 1
                continue
            side_pos[s, p.rstrip()] += 1
            key = a * n_nodes + b
            if key <= prev:
                unsorted += 1
            prev = key
            if a == b:
                self_loops += 1
            if not (0 <= a < n_nodes and 0 <= b < n_nodes):
                bad_ids += 1
            elif closure_checked and node_mod[b] != node_mod[a] and not (clo[node_mod[a]] >> node_mod[b]) & 1:
                outside_src[a] += 1
    n_outside = sum(outside_src.values())
    n_edges = sum(side_pos.values())
    side_c = {sd: sum(c for (s, _p), c in side_pos.items() if s == str(sd)) for sd in SIDES}
    pos_c = {ps: sum(c for (_s, p), c in side_pos.items() if p == str(ps)) for ps in POSITIONS}
    bad_side_pos = n_edges - sum(side_c.values()) + n_edges - sum(pos_c.values())
    n_value = side_c[2] + side_c[3]

    # --- members: kernel name -> (status, module id); unsafe names ------------------------------
    # status: "node" (its own node), "folded" (merged into another node), "transparent" (no node)
    members: dict[str, tuple[str, int]] = {}
    unsafe: set[str] = set()
    role_c: collections.Counter = collections.Counter()
    rule_c: collections.Counter = collections.Counter()
    rep_c: collections.Counter = collections.Counter()
    const_per_mod: collections.Counter = collections.Counter()
    dup_members: list[str] = []
    bad_rows = bad_rep = self_mismatch = fold_outside = 0
    with (args.raw / "members.tsv").open() as f:
        for line in f:
            parts = line.rstrip("\n").split("\t")
            try:
                name, rep_s, role, rule, unsafe_s, m_s = parts
                rep, mi = int(rep_s), int(m_s)
            except ValueError:
                bad_rows += 1
                continue
            if role not in ROLES or not 0 <= mi < len(modules):
                bad_rows += 1
                continue
            if name in members:
                dup_members.append(name)
            role_c[role] += 1
            rule_c[role, rule] += 1
            const_per_mod[mi] += 1
            if (rep == -1) != (role == "transparent") or rep >= n_nodes:
                bad_rep += 1
            elif rep >= 0:
                rep_c[rep] += 1
                if role == "self" and node_names[rep] != name:
                    self_mismatch += 1
                rm = node_mod[rep]
                if closure_checked and rm != mi and not (clo[mi] >> rm) & 1:
                    fold_outside += 1
            members[name] = ("node" if role == "self" else "transparent" if role == "transparent" else "folded", mi)
            if unsafe_s == "unsafe":
                unsafe.add(name)
    n_members_mismatch = sum(1 for i, k in enumerate(node_n_members) if rep_c.get(i, 0) != k)
    n_const_mismatch = sum(1 for i, m in enumerate(modules) if const_per_mod.get(i, 0) != m["n_const"])
    del rep_c, const_per_mod, clo

    # --- api.jsonl reconciliation ----------------------------------------------------------------
    api_roots = {r.strip() for r in args.api_roots.split(",") if r.strip()}
    recon: dict = {}
    if args.api and args.api.is_file():
        api = load_api(args.api)
        status = collections.Counter()
        crosstab: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
        missing: list[str] = []
        api_transparent: list[str] = []
        for name, (kind, _mod) in api.items():
            if name not in members:
                st = "missing"
                missing.append(name)
            else:
                st, _ = members[name]
                if st == "transparent":
                    api_transparent.append(name)
            status[st] += 1
            crosstab[kind][st] += 1
        ours_public = {
            n for n, (_st, mi) in members.items()
            if mod_pkg[mi] in api_roots and not n.startswith("_private.")
        }
        extra = ours_public - api.keys()
        extra_internal = sorted(n for n in extra if is_internal_detail(n))
        extra_unsafe = sorted(n for n in extra if n in unsafe and not is_internal_detail(n))
        rest = [n for n in extra if n not in unsafe and not is_internal_detail(n)]
        extra_reserved = sorted(n for n in rest if RESERVED_CONGR.search(n))
        extra_other = sorted(n for n in rest if not RESERVED_CONGR.search(n))
        recon = {
            "api_roots": sorted(api_roots),
            "api_names": len(api),
            "status": dict(status),
            "by_api_kind": {k: dict(v) for k, v in sorted(crosstab.items())},
            "missing_count": len(missing),
            "missing_sample": missing[:30],
            "transparent_count": len(api_transparent),
            "transparent_sample": sorted(api_transparent)[:30],
            "extra_public": len(extra),
            "extra_internal_detail": len(extra_internal),
            "extra_unsafe": len(extra_unsafe),
            "extra_reserved_congr": len(extra_reserved),
            "extra_reserved_congr_sample": extra_reserved[:20],
            "extra_other": len(extra_other),
            "extra_other_sample": extra_other[:40],
        }

    # --- derived measurements -------------------------------------------------------------------
    tm = unit.get("timing_ms", {})
    unit_seconds = (tm.get("import", 0) + tm.get("extract", 0) + tm.get("write", 0)) / 1000 if tm else None
    wall = timing.get("extract_wall_seconds")
    extract_s = wall if wall is not None else unit_seconds
    rss_candidates = [timing.get("peak_rss_bytes")]
    if unit.get("peak_rss_mb") is not None:
        rss_candidates.append(unit["peak_rss_mb"] * 1024**2)
    rss_known = [r for r in rss_candidates if r is not None]
    rss = max(rss_known) if rss_known else None
    tar_bytes: int | None = int(info["RAW_TAR_ZST_BYTES"]) if info.get("RAW_TAR_ZST_BYTES") else None
    if tar_bytes is None and args.tarball and args.tarball.is_file():
        tar_bytes = args.tarball.stat().st_size
    raw_bytes = int(info["RAW_BYTES"]) if info.get("RAW_BYTES") else None
    slowest = unit.get("slowest", {})
    by_ms, by_sub = slowest.get("by_ms", []), slowest.get("by_subterms", [])
    capped_nodes = counts.get("capped_nodes", 0)
    capped_trans = counts.get("capped_transparent", 0)

    # --- checks ----------------------------------------------------------------------------------
    checks: list[tuple[str, str, bool | None, str]] = []

    def check(group: str, name: str, ok: bool | None, detail: str) -> None:
        checks.append((group, name, ok, detail))

    # M1 acceptance
    src = "wall clock of the extractor process" if wall is not None else "unit.json import + extract + write"
    check("M1", "import + extraction ≤ 10 min",
          None if extract_s is None else extract_s <= THRESHOLDS["extract_seconds_max"],
          "n/a" if extract_s is None else
          f"{extract_s:.1f} s ({src}; import {tm.get('import', 0) / 1000:.1f} s, extract "
          f"{tm.get('extract', 0) / 1000:.1f} s, write {tm.get('write', 0) / 1000:.1f} s)")
    check("M1", "peak RSS ≤ 12 GB", None if rss is None else rss <= THRESHOLDS["peak_rss_bytes_max"],
          f"{fmt_gb(rss)} (time: {fmt_gb(timing.get('peak_rss_bytes'))}; VmHWM: "
          f"{'n/a' if unit.get('peak_rss_mb') is None else str(unit['peak_rss_mb']) + ' MiB'})")
    check("M1", "raw.tar.zst ≤ 150 MB", None if tar_bytes is None else tar_bytes <= THRESHOLDS["tarball_bytes_max"],
          fmt_mb(tar_bytes) + (f" from {fmt_mb(raw_bytes)} uncompressed" if raw_bytes else ""))
    check("M1", "no duplicate kernel names", not dup_node_names and not dup_members,
          f"{len(dup_node_names)} duplicate node names, {len(dup_members)} duplicate members.tsv names"
          + (f": {', '.join(code(n) for n in (dup_node_names + dup_members)[:5])}" if dup_node_names or dup_members else ""))
    want = min(20, n_nodes)
    check("M1", "20 slowest and largest declarations logged", len(by_ms) >= want and len(by_sub) >= want,
          f"{len(by_ms)} by time, {len(by_sub)} by subterms (tables below)")
    capped_share = capped_nodes / n_nodes if n_nodes else 0.0
    n_trans_memo = unit.get("memo", {}).get("trans", 0)
    capped_trans_share = capped_trans / n_trans_memo if n_trans_memo else 0.0
    check("M1", "subterm-cap fallback rare (≤ 1% of nodes and of transparent constants)",
          capped_share <= THRESHOLDS["capped_node_share_max"]
          and capped_trans_share <= THRESHOLDS["capped_node_share_max"],
          f"{capped_nodes:,} capped nodes ({capped_share:.2%}; all their edges get pos 3), {capped_trans:,} capped "
          f"transparent constants ({capped_trans_share:.2%} of {n_trans_memo:,} memoised), "
          f"{pos_c[3]:,} edges with pos 3 ({pct(pos_c[3], n_edges)}); cap {unit.get('subterm_cap'):,}, "
          f"max depth {unit.get('max_depth'):,}")
    # M0 checks that still apply
    job_s = None
    if info.get("JOB_START") and info.get("EXTRACT_END"):
        job_s = int(info["EXTRACT_END"]) - int(info["JOB_START"])
    check("M0", "job time ≤ 60 min", None if job_s is None else job_s <= THRESHOLDS["job_seconds_max"],
          "n/a" if job_s is None else f"{job_s / 60:.1f} min (start → end of extraction)")
    free_kb = info.get("MIN_FREE_KB")
    free_b = int(free_kb) * 1024 if free_kb else None
    check("M0", "free disk at peak ≥ 1 GiB", None if free_b is None else free_b >= THRESHOLDS["free_disk_bytes_min"],
          fmt_bytes(free_b))
    priv = info.get("PRIVATE_OLEANS") or None
    check("M0", ".olean.private files present", None if priv is None else int(priv) > 0,
          f"{priv} files" if priv else "n/a")
    axioms = counts.get("axioms", -1)
    sanity = unit.get("sanity", {})
    type_mode = unit.get("edges_mode") == "type"
    check("M0", "proof bodies loaded (axioms ≤ 1000)",
          None if type_mode else 0 <= axioms <= THRESHOLDS["axioms_max"],
          f"{axioms:,} axiom constants; extractor sanity check "
          + ("not applied (ATLAS_EDGES=type)" if not sanity.get("checked", True)
             else f"{'ok' if sanity.get('ok') else 'FAILED'} (threshold {sanity.get('threshold')})")
          + (f", exit code {info['EXTRACT_EXIT']}" if info.get("EXTRACT_EXIT") else ""))
    share = n_value / n_edges if n_edges else 0.0
    check("M0", "value (proof/body) edges present (≥ 30%)",
          share >= THRESHOLDS["value_edge_share_min"] if unit.get("edges_mode") != "type" else None,
          f"{n_value:,} edges with a value side (2 or 3) / {n_edges:,} = {share:.1%}"
          + (" (ATLAS_EDGES=type: statement edges only)" if unit.get("edges_mode") == "type" else ""))
    has_archive = "Archive" in kinds_by_root
    check("M0", "Archive landmarks present", theorems100 > 0 if has_archive else None,
          f"{theorems100} Theorems100.* nodes" if has_archive else "Archive not extracted")
    # format integrity (cheap invariants that catch extractor regressions)
    mism = {}
    for k, got in [("modules", len(modules)), ("nodes", n_nodes), ("edges", n_edges),
                   ("constants", len(members)), ("transparent", role_c["transparent"]),
                   ("modules_with_title", n_titled)]:
        if counts.get(k) != got:
            mism[k] = (counts.get(k), got)
    if counts.get("roles") != {r: role_c.get(r, 0) for r in ROLES} and counts.get("roles") is not None:
        mism["roles"] = (counts.get("roles"), dict(role_c))
    if counts.get("edges_side") != {"type": side_c[1], "value": side_c[2], "both": side_c[3]}:
        mism["edges_side"] = (counts.get("edges_side"), side_c)
    if counts.get("edges_pos") != {"explicit": pos_c[0], "implicit": pos_c[1], "inst_implicit": pos_c[2],
                                   "other": pos_c[3]}:
        mism["edges_pos"] = (counts.get("edges_pos"), pos_c)
    if n_const_sum != len(members):
        mism["sum(n_const)"] = (n_const_sum, len(members))
    check("format", "unit.json counts match the files", not mism,
          "all match" if not mism else "; ".join(f"{k}: unit {a} vs files {b}" for k, (a, b) in mism.items()))
    check("format", "edges.tsv well-formed",
          bad_lines == 0 and bad_ids == 0 and self_loops == 0 and unsorted == 0 and bad_side_pos == 0,
          f"{bad_lines} malformed lines, {bad_ids} bad ids, {self_loops} self-loops, {unsorted} rows out of "
          f"(src, dst) order or repeated, {bad_side_pos} bad side/pos values")
    check("format", "members.tsv consistent with nodes",
          bad_rows == 0 and bad_rep == 0 and self_mismatch == 0 and n_members_mismatch == 0
          and n_const_mismatch == 0 and node_ids_ok and module_ids_ok,
          f"{bad_rows} malformed rows, {bad_rep} rep_i/role mismatches (rep_i = -1 iff transparent), "
          f"{self_mismatch} self rows not pointing at their node, {n_members_mismatch} nodes whose n_members "
          f"differs, {n_const_mismatch} modules whose n_const differs"
          + ("" if node_ids_ok and module_ids_ok else ", ids not dense"))
    inv = {k: counts.get(k) for k in ("dangling", "fold_cycles", "tsv_escaped")}
    check("format", "extractor invariants zero", all(v == 0 for v in inv.values()),
          ", ".join(f"{k} {v}" for k, v in inv.items()))
    check("format", "edges and folds stay within each module's imports",
          n_outside == 0 and fold_outside == 0 if closure_checked else None,
          (f"{n_outside:,} edges from {len(outside_src):,} nodes point into a module the source module does not "
           f"import; {fold_outside:,} constants fold into a node of a module they do not import"
           + (": " + ", ".join(f"{code(user_name(node_names[a]))} {c}" for a, c in outside_src.most_common(5))
              if outside_src else ""))
          if closure_checked else f"n/a at olean level {unit.get('olean_level')} (imports not all loaded)")
    if recon:
        check("api", "every api.jsonl name accounted for", recon["missing_count"] == 0,
              f"{recon['missing_count']} missing of {recon['api_names']:,}")
        check("api", "no api.jsonl name is transparent (left without a node)", recon["transparent_count"] == 0,
              f"{recon['transparent_count']} transparent (0 on Mathlib in M0)"
              + (": " + ", ".join(code(n) for n in recon["transparent_sample"][:5]) if recon["transparent_count"] else ""))
        check("api", "no unexplained extra names", recon["extra_other"] == 0,
              f"{recon['extra_other']} public {'/'.join(recon['api_roots'])} names not in api.jsonl that are not "
              f"internal, unsafe or on-demand congruence lemmas")
    else:
        check("api", "every api.jsonl name accounted for", None, "api.jsonl not available")

    failed = [c for c in checks if c[2] is False]
    unknown = [c for c in checks if c[2] is None]

    # --- report ----------------------------------------------------------------------------------
    roots = unit.get("roots", [])
    subject = f"Mathlib `{title_ref}`" if title_ref else f"`{' '.join(roots)}`"
    L: list[str] = [f"# Extraction report (atlas-raw/1): {subject}", ""]
    rev = unit.get("rev") or info.get("MATHLIB_SHA")
    L.append(f"- Package: {unit.get('package') or 'n/a'}; commit: `{rev or 'n/a'}`; tag: {unit.get('tag') or info.get('MATHLIB_TAG') or 'n/a'}; "
             f"toolchain: `{info.get('TOOLCHAIN') or unit.get('toolchain')}` (Lean {unit.get('toolchain')})")
    L.append(f"- Roots: {', '.join(roots)}; olean level: {unit.get('olean_level')}; edges: {unit.get('edges_mode')}; "
             f"subterm cap {unit.get('subterm_cap'):,}, max depth {unit.get('max_depth'):,}")
    deps = unit.get("deps", [])
    L.append(f"- Extractor: `{unit.get('extractor_sha') or info.get('EXTRACTOR_SHA') or 'n/a'}`; deps ({len(deps)}): "
             + (", ".join(f"{d.get('name')}@{(d.get('rev') or '?')[:8]}" for d in deps) or "none recorded")
             + (f"; runner {info['RUNNER']}" if info.get("RUNNER") else "")
             + (f"; extractor exit code {info['EXTRACT_EXIT']}" if info.get("EXTRACT_EXIT") else ""))
    L.append(f"- Verdict: **{'PASS' if not failed else 'FAIL'}**"
             + (f" ({len(failed)} failed: {', '.join(c[1] for c in failed)})" if failed else "")
             + (f" ({len(unknown)} check(s) not measurable here)" if unknown else ""))
    L += ["", "## Checks", "", "| | Check | Result | Detail |", "|---|---|---|---|"]
    for group, name, ok, detail in checks:
        L.append(f"| {group} | {name} | {'✅' if ok else ('❌' if ok is False else '—')} | {detail} |")
    L += ["", "## Measurements", "", "| Metric | Value |", "|---|---|"]
    rows: list[tuple[str, str]] = [
        ("modules (with doc title)", f"{len(modules):,} ({n_titled:,})"),
        ("constants", f"{len(members):,}"),
        ("nodes", f"{n_nodes:,}"),
        ("transparent constants", f"{role_c['transparent']:,}"),
        ("edges", f"{n_edges:,}"),
        ("axioms", f"{axioms:,}"),
        ("timing import / extract / write", f"{tm.get('import', 0):,} / {tm.get('extract', 0):,} / {tm.get('write', 0):,} ms"),
        ("extractor wall time", "n/a" if wall is None else f"{wall:.1f} s"),
        ("peak RSS", fmt_bytes(rss)),
        ("raw.tar.zst", fmt_mb(tar_bytes)),
        ("raw output uncompressed", fmt_mb(raw_bytes)),
        ("memo fold / node ids / transparent (entries)",
         f"{unit.get('memo', {}).get('fold', 0):,} / {unit.get('memo', {}).get('node_ids', 0):,} / "
         f"{unit.get('memo', {}).get('trans', 0):,} ({unit.get('memo', {}).get('trans_entries', 0):,})"),
        ("walk expansions: nodes / transparent constants",
         f"{unit.get('memo', {}).get('node_expansions', 0):,} / {unit.get('memo', {}).get('trans_expansions', 0):,}"),
        ("display-name collisions (nodes)", f"{display_collisions:,}"),
        ("repeated constNames entries skipped", f"{counts.get('repeated_const_entries', 0):,}"),
    ]
    for k in ["LAKE_DU", "CACHE_GET_SECONDS", "PRIVATE_OLEANS"]:
        if k in info:
            rows.append((k.lower(), info[k]))
    L += [f"| {k} | {v} |" for k, v in rows]
    L += ["", "## Edges by side and argument position", "",
          "| side \\ pos | " + " | ".join(POSITIONS.values()) + " | total |",
          "|---" * (len(POSITIONS) + 2) + "|"]
    for sd, sname in SIDES.items():
        cells = [f"{side_pos.get((str(sd), str(ps)), 0):,}" for ps in POSITIONS]
        L.append(f"| {sd} {sname} | " + " | ".join(cells) + f" | {side_c[sd]:,} ({pct(side_c[sd], n_edges)}) |")
    L.append("| total | " + " | ".join(f"{pos_c[ps]:,} ({pct(pos_c[ps], n_edges)})" for ps in POSITIONS)
             + f" | {n_edges:,} |")
    L += ["", "## Nodes by library root", "",
          "| Root | Modules | Nodes | theorem | def | instance | structure/class/inductive | other |",
          "|---|---|---|---|---|---|---|---|"]
    for root, c in sorted(kinds_by_root.items(), key=lambda kv: -sum(kv[1].values())):
        types = c["structure"] + c["class"] + c["inductive"]
        other = sum(c.values()) - c["theorem"] - c["def"] - c["instance"] - types
        L.append(f"| {root} | {modules_by_root[root]:,} | {sum(c.values()):,} | {c['theorem']:,} | {c['def']:,} | "
                 f"{c['instance']:,} | {types:,} | {other:,} |")
    L += ["", "Flags: " + ", ".join(f"{k} {flag_counts[k]:,}" for k in FLAGS)
          + f"; deprecated {n_deprecated:,}; has_doc {n_doc:,}; no range {n_no_range:,}; "
            f"structures with parents {n_with_parents:,} ({counts.get('struct_parents', 0):,} parent refs)."]
    L += ["", "## Folding (members.tsv)", "", "| Role | Constants |", "|---|---|"]
    L += [f"| {r} | {role_c.get(r, 0):,} |" for r in ROLES]
    L += ["", f"Most frequent of {len(rule_c)} (role, rule) pairs: "
          + ", ".join(f"{role}/{code(rule)} {c:,}" for (role, rule), c in rule_c.most_common(15)) + "."]
    for title, entries in [("Slowest declarations (whole per-node processing)", by_ms),
                           ("Largest declarations (walk expansions: type, value and the transparent "
                            "constants first walked for it)", by_sub)]:
        L += ["", f"## {title}", "", "| # | Declaration | ms | subterms | capped |", "|---|---|---|---|---|"]
        for i, e in enumerate(entries, 1):
            L.append(f"| {i} | {code(user_name(e['name']))} | {e['ms']:.1f} | {e['subterms']:,} | "
                     f"{'yes' if e.get('capped') else ''} |")
    if recon:
        L += ["", "## Reconciliation with Mathlib's api.jsonl (exact name set)", "",
              f"api.jsonl lists {recon['api_names']:,} non-private, non-internal constants. Status in our extraction:",
              "", "| api kind | node | folded into parent | transparent | missing |", "|---|---|---|---|---|"]
        for k, c in recon["by_api_kind"].items():
            L.append(f"| {k} | {c.get('node', 0):,} | {c.get('folded', 0):,} | {c.get('transparent', 0):,} | "
                     f"{c.get('missing', 0):,} |")
        L += ["", f"Public {'/'.join(recon['api_roots'])} constants we have that api.jsonl does not: "
                  f"{recon['extra_public']:,}. Of these, {recon['extra_internal_detail']:,} are `isInternalDetail` and "
                  f"{recon['extra_unsafe']:,} are `unsafe`; api.jsonl excludes both by definition. "
                  f"{recon['extra_reserved_congr']:,} are congruence lemmas that Lean generates on demand for reserved "
                  f"names (`.hcongr_N`, `.congr_simp`, `.congr_eq_N`), stored in the first module that used them. "
                  f"{recon['extra_other']:,} are unexplained."]
        if recon["extra_reserved_congr_sample"]:
            L += ["", "On-demand congruence lemmas: " + ", ".join(code(n) for n in recon["extra_reserved_congr_sample"])]
        if recon["missing_sample"]:
            L += ["", "Missing sample: " + ", ".join(code(n) for n in recon["missing_sample"])]
        if recon["transparent_sample"]:
            L += ["", "Transparent api.jsonl names (no node of their own; their dependencies pass through): "
                  + ", ".join(code(n) for n in recon["transparent_sample"])]
        if recon["extra_other_sample"]:
            L += ["", "Other extras sample: " + ", ".join(code(n) for n in recon["extra_other_sample"])]
    L.append("")
    report = "\n".join(L)
    (args.out / "report.md").write_text(report)
    metrics = {
        "ok": not failed,
        "schema": unit.get("schema"),
        "info": info,
        "timing": timing,
        "unit": {k: v for k, v in unit.items() if k != "slowest"},
        "measured": {
            "modules": len(modules), "constants": len(members), "nodes": n_nodes, "edges": n_edges,
            "edges_side": {SIDES[k]: v for k, v in side_c.items()},
            "edges_pos": {POSITIONS[k]: v for k, v in pos_c.items()},
            "edges_side_pos": {f"{s}/{p}": c for (s, p), c in sorted(side_pos.items())},
            "value_edge_share": share,
            "edges_outside_imports": n_outside if closure_checked else None,
            "edges_outside_imports_sources": {node_names[a]: c for a, c in outside_src.most_common(50)},
            "folds_outside_imports": fold_outside if closure_checked else None,
            "extract_seconds": extract_s, "peak_rss_bytes": rss,
            "raw_tar_zst_bytes": tar_bytes, "raw_bytes": raw_bytes,
            "display_name_collisions": display_collisions,
            "flags": {k: flag_counts[k] for k in FLAGS},
            "deprecated": n_deprecated, "has_doc": n_doc, "no_range": n_no_range,
            "roles": {r: role_c.get(r, 0) for r in ROLES},
            "rules": {f"{role}\t{rule}": c for (role, rule), c in sorted(rule_c.items())},
            "duplicate_names": {"nodes": dup_node_names[:50], "members": dup_members[:50]},
        },
        "nodes_by_root": {r: dict(c) for r, c in kinds_by_root.items()},
        "theorems100_nodes": theorems100,
        "slowest": slowest,
        "reconciliation": recon,
        "checks": [{"group": g, "check": n, "ok": ok, "detail": d} for g, n, ok, d in checks],
    }
    (args.out / "metrics.json").write_text(json.dumps(metrics, indent=1))
    print(report)
    if os.environ.get("GITHUB_ACTIONS") == "true":
        def esc(v: str, prop: bool = False) -> str:  # workflow-command escaping
            v = v.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
            return v.replace(":", "%3A").replace(",", "%2C") if prop else v
        for group, name, _ok, detail in failed:
            print(f"::error title={esc(f'{group} check failed - {name}', prop=True)}::{esc(detail)}")
    if step_summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(step_summary, "a") as f:
            f.write(report + "\n")
    return 1 if (args.strict and failed) else 0


if __name__ == "__main__":
    sys.exit(main())
