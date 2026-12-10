#!/usr/bin/env python3
"""M0 spike report: measurements, sanity checks and exact name-set reconciliation.

Reads the output of `atlas-extract` (nodes.jsonl, edges.jsonl, members.tsv, summary.json),
optional run metadata written by the spike workflow (meta/info.env, meta/time.txt), and
optionally Mathlib's `api.jsonl` for the same commit (from its CI `import-graph` artifact).
Writes report.md and metrics.json, and checks them against the M0 thresholds in PLAN.md §11.

Standard library only, so it runs on a bare CI runner:

    python3 scripts/m0_report.py --raw raw --meta meta --api api.jsonl --out report
"""
from __future__ import annotations

import argparse
import collections
import json
import os
import re
import sys
from pathlib import Path

# M0 thresholds (PLAN.md §11). RSS and disk in bytes, time in seconds.
THRESHOLDS = {
    "job_seconds_max": 60 * 60,
    "peak_rss_bytes_max": 13 * 1024**3,
    "free_disk_bytes_min": 1 * 1024**3,
    "axioms_max": 1000,          # ~12 on Lean core; explodes (83k on core) when proof bodies are missing
    "value_edge_share_min": 0.30,  # 0.69 on Lean core
}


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


def root_of(module: str) -> str:
    return module.split(".", 1)[0]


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


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--raw", type=Path, required=True, help="atlas-extract output directory")
    ap.add_argument("--meta", type=Path, help="spike metadata directory (info.env, time.txt)")
    ap.add_argument("--api", type=Path, help="Mathlib api.jsonl (or older decls.txt) for the same commit")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--strict", action="store_true", help="exit 1 if any threshold fails")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)

    summary_path = args.raw / "summary.json"
    if not summary_path.is_file():
        msg = f"# M0 report\n\n**Extraction produced no summary.json** in `{args.raw}`: the extract step failed. See the job log and meta/time.txt.\n"
        (args.out / "report.md").write_text(msg)
        (args.out / "metrics.json").write_text(json.dumps({"ok": False, "error": "no summary.json"}, indent=1))
        print(msg)
        return 1
    summary = json.loads(summary_path.read_text())
    info = parse_info_env(args.meta / "info.env") if args.meta else {}
    timing = parse_time(args.meta / "time.txt") if args.meta else {}

    # --- nodes by root and kind -------------------------------------------------------------
    node_kinds_by_root: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
    theorems100 = 0
    with (args.raw / "nodes.jsonl").open() as f:
        for line in f:
            d = json.loads(line)
            node_kinds_by_root[root_of(d["module"])][d["kind"]] += 1
            if d["name"].startswith("Theorems100."):
                theorems100 += 1

    # --- edges by kind (substring count: fast on 10M+ lines) ---------------------------------
    n_type = n_value = 0
    with (args.raw / "edges.jsonl").open() as f:
        for line in f:
            if '"kind":"value"' in line:
                n_value += 1
            else:
                n_type += 1
    n_edges = n_type + n_value

    # --- members: kernel name -> (representative, module); unsafe names ----------------------
    members: dict[str, tuple[str, str]] = {}
    unsafe: set[str] = set()
    with (args.raw / "members.tsv").open() as f:
        for line in f:
            parts = line.rstrip("\n").split("\t")
            if len(parts) >= 3:
                members[parts[0]] = (parts[1], parts[2])
                if len(parts) >= 4 and "unsafe" in parts[3]:
                    unsafe.add(parts[0])

    # --- api.jsonl reconciliation ------------------------------------------------------------
    recon: dict = {}
    if args.api and args.api.is_file():
        api = load_api(args.api)
        status = collections.Counter()
        crosstab: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
        missing: list[str] = []
        for name, (kind, _mod) in api.items():
            if name not in members:
                st = "missing"
                missing.append(name)
            else:
                rep, _ = members[name]
                st = "node" if rep == name else ("transparent" if rep == "" else "folded")
            status[st] += 1
            crosstab[kind][st] += 1
        ours_public = {
            n for n, (_rep, mod) in members.items()
            if root_of(mod) == "Mathlib" and not n.startswith("_private.")
        }
        extra = ours_public - api.keys()
        extra_internal = sorted(n for n in extra if is_internal_detail(n))
        extra_unsafe = sorted(n for n in extra if n in unsafe and not is_internal_detail(n))
        rest = [n for n in extra if n not in unsafe and not is_internal_detail(n)]
        extra_reserved = sorted(n for n in rest if RESERVED_CONGR.search(n))
        extra_other = sorted(n for n in rest if not RESERVED_CONGR.search(n))
        recon = {
            "api_names": len(api),
            "status": dict(status),
            "by_api_kind": {k: dict(v) for k, v in sorted(crosstab.items())},
            "missing_count": len(missing),
            "missing_sample": missing[:30],
            "extra_public_mathlib": len(extra),
            "extra_internal_detail": len(extra_internal),
            "extra_unsafe": len(extra_unsafe),
            "extra_reserved_congr": len(extra_reserved),
            "extra_reserved_congr_sample": extra_reserved[:20],
            "extra_other": len(extra_other),
            "extra_other_sample": extra_other[:40],
        }

    # --- checks ------------------------------------------------------------------------------
    checks: list[tuple[str, bool | None, str]] = []

    def check(name: str, ok: bool | None, detail: str) -> None:
        checks.append((name, ok, detail))

    job_s = None
    if info.get("JOB_START") and info.get("EXTRACT_END"):
        job_s = int(info["EXTRACT_END"]) - int(info["JOB_START"])
    check("job time ≤ 60 min", None if job_s is None else job_s <= THRESHOLDS["job_seconds_max"],
          "n/a" if job_s is None else f"{job_s / 60:.1f} min (start → end of extraction)")
    rss = timing.get("peak_rss_bytes")
    check("peak RSS ≤ 13 GiB", None if rss is None else rss <= THRESHOLDS["peak_rss_bytes_max"], fmt_bytes(rss))
    free_kb = info.get("MIN_FREE_KB")
    free_b = int(free_kb) * 1024 if free_kb else None
    check("free disk at peak ≥ 1 GiB", None if free_b is None else free_b >= THRESHOLDS["free_disk_bytes_min"],
          fmt_bytes(free_b))
    priv = info.get("PRIVATE_OLEANS") or None
    check(".olean.private files present", None if priv is None else int(priv) > 0, f"{priv} files" if priv else "n/a")
    check("proof bodies loaded (axioms ≤ 1000)", summary["axioms"] <= THRESHOLDS["axioms_max"],
          f"{summary['axioms']} axiom constants")
    share = n_value / n_edges if n_edges else 0.0
    check("value (proof/body) edges present (≥ 30%)", share >= THRESHOLDS["value_edge_share_min"],
          f"{n_value:,} value / {n_edges:,} edges = {share:.1%}")
    check("Archive landmarks present", theorems100 > 0 if "Archive" in node_kinds_by_root else None,
          f"{theorems100} Theorems100.* nodes" if "Archive" in node_kinds_by_root else "Archive not extracted")
    if recon:
        check("every api.jsonl name accounted for", recon["missing_count"] == 0,
              f"{recon['missing_count']} missing of {recon['api_names']:,}")
        check("no unexplained extra names", recon["extra_other"] == 0,
              f"{recon['extra_other']} public Mathlib names not in api.jsonl that are not internal, unsafe "
              f"or on-demand congruence lemmas")
    else:
        check("every api.jsonl name accounted for", None, "api.jsonl not available")

    failed = [c for c in checks if c[1] is False]
    unknown = [c for c in checks if c[1] is None]

    # --- write report ------------------------------------------------------------------------
    L: list[str] = []
    L.append(f"# M0 spike report: Mathlib `{info.get('MATHLIB_REF', '?')}`")
    L.append("")
    L.append(f"- Mathlib commit: `{info.get('MATHLIB_SHA', '?')}`; toolchain: `{info.get('TOOLCHAIN', summary.get('lean_version', '?'))}`")
    L.append(f"- Roots: {', '.join(summary.get('roots', []))}; olean level: {summary.get('olean_level')}")
    L.append(f"- Verdict: **{'PASS' if not failed else 'FAIL'}**"
             + (f" ({len(unknown)} check(s) not measurable)" if unknown else ""))
    L.append("")
    L.append("## Checks")
    L.append("")
    L.append("| Check | Result | Detail |")
    L.append("|---|---|---|")
    for name, ok, detail in checks:
        L.append(f"| {name} | {'✅' if ok else ('❌' if ok is False else '—')} | {detail} |")
    L.append("")
    L.append("## Measurements")
    L.append("")
    L.append("| Metric | Value |")
    L.append("|---|---|")
    for k in ["modules", "constants", "transparent", "nodes", "edges", "axioms", "import_ms", "extract_ms"]:
        L.append(f"| {k} | {summary.get(k, 'n/a'):,} |" if isinstance(summary.get(k), int) else f"| {k} | {summary.get(k)} |")
    L.append(f"| type edges | {n_type:,} |")
    L.append(f"| value edges | {n_value:,} |")
    L.append(f"| extract wall time | {timing.get('extract_wall_seconds', 'n/a')} s |")
    L.append(f"| peak RSS | {fmt_bytes(rss)} |")
    for k in ["LAKE_DU", "CACHE_GET_SECONDS"]:
        if k in info:
            L.append(f"| {k.lower()} | {info[k]} |")
    L.append("")
    L.append("## Nodes by library root")
    L.append("")
    L.append("| Root | Nodes | theorem | def | instance | structure/class/inductive |")
    L.append("|---|---|---|---|---|---|")
    for root, c in sorted(node_kinds_by_root.items(), key=lambda kv: -sum(kv[1].values())):
        types = c["structure"] + c["class"] + c["inductive"]
        L.append(f"| {root} | {sum(c.values()):,} | {c['theorem']:,} | {c['def']:,} | {c['instance']:,} | {types:,} |")
    if recon:
        L.append("")
        L.append("## Reconciliation with Mathlib's api.jsonl (exact name set)")
        L.append("")
        L.append(f"api.jsonl lists {recon['api_names']:,} non-private, non-internal Mathlib constants. Status in our extraction:")
        L.append("")
        L.append("| api kind | node | folded into parent | transparent | missing |")
        L.append("|---|---|---|---|---|")
        for k, c in recon["by_api_kind"].items():
            L.append(f"| {k} | {c.get('node', 0):,} | {c.get('folded', 0):,} | {c.get('transparent', 0):,} | {c.get('missing', 0):,} |")
        L.append("")
        L.append(f"Public Mathlib constants we have that api.jsonl does not: {recon['extra_public_mathlib']:,}. "
                 f"Of these, {recon['extra_internal_detail']:,} are `isInternalDetail` and {recon['extra_unsafe']:,} are `unsafe`; "
                 f"api.jsonl excludes both by definition. {recon.get('extra_reserved_congr', 0):,} are congruence lemmas "
                 f"that Lean generates on demand for reserved names (`.hcongr_N`, `.congr_simp`, `.congr_eq_N`), "
                 f"stored in the first Mathlib module that used them. {recon['extra_other']:,} are unexplained.")
        if recon.get("extra_reserved_congr_sample"):
            L.append("")
            L.append("On-demand congruence lemmas: " + ", ".join(f"`{n}`" for n in recon["extra_reserved_congr_sample"]))
        if recon["missing_sample"]:
            L.append("")
            L.append("Missing sample: " + ", ".join(f"`{n}`" for n in recon["missing_sample"]))
        if recon["extra_other_sample"]:
            L.append("")
            L.append("Other extras sample: " + ", ".join(f"`{n}`" for n in recon["extra_other_sample"]))
    L.append("")
    report = "\n".join(L)
    (args.out / "report.md").write_text(report)
    metrics = {
        "ok": not failed,
        "info": info,
        "summary": summary,
        "timing": timing,
        "edges": {"type": n_type, "value": n_value},
        "nodes_by_root": {r: dict(c) for r, c in node_kinds_by_root.items()},
        "theorems100_nodes": theorems100,
        "reconciliation": recon,
        "checks": [{"check": n, "ok": ok, "detail": d} for n, ok, d in checks],
    }
    (args.out / "metrics.json").write_text(json.dumps(metrics, indent=1))
    print(report)
    if step_summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(step_summary, "a") as f:
            f.write(report + "\n")
    return 1 if (args.strict and failed) else 0


if __name__ == "__main__":
    sys.exit(main())
