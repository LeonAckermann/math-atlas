#!/usr/bin/env python3
"""Build the data for the module-level preview map (web/preview/).

Input: an unpacked Mathlib `import-graph` CI artifact (api.jsonl, import_graph.dot, imports.json,
crossrefs.json), e.g. from `scripts/archive_import_graph.py --commit <sha> --out DIR`, and
optionally Mathlib's docs/100.yaml for landmark labels.
Output: web/preview/data.js (`window.ATLAS_DATA = {...}`), consumed by web/preview/index.html.

This is a preview of PLAN.md's "world/area/city" levels using only module-level data: nodes are
Mathlib files, edges are direct imports, size is the number of declarations. Layout: igraph
Fruchterman-Reingold on the import graph plus one virtual hub per area (PLAN.md §6.7).

    cd pipeline && uv run python ../scripts/build_module_map.py --artifact DIR [--list100 100.yaml]
"""
from __future__ import annotations

import argparse
import collections
import json
import re
import time
from pathlib import Path

import igraph as ig
import numpy as np

# Three colour groups + neutral machinery. A map is an all-pairs colour form (any two areas can
# touch), and only three categorical hues stay distinguishable all-pairs, including under colour-vision
# deficiency (dataviz validator). Finer identity comes from the area labels drawn on the map.
FAMILIES = [
    ("Algebra & categories", ["Algebra", "GroupTheory", "RingTheory", "FieldTheory", "LinearAlgebra",
                              "RepresentationTheory", "NumberTheory", "CategoryTheory", "AlgebraicGeometry",
                              "AlgebraicTopology", "Condensed"]),
    ("Analysis, topology & geometry", ["Analysis", "MeasureTheory", "Probability", "Dynamics", "InformationTheory",
                                       "Topology", "Geometry"]),
    ("Foundations & discrete", ["Data", "Order", "SetTheory", "Logic", "ModelTheory", "Control", "Basic", "Init",
                                "Combinatorics", "Computability"]),
]
MACHINERY = "Machinery"  # Tactic, Lean, Util, Testing, Deprecated, anything unknown
AREA_TO_FAMILY = {a: i for i, (_, areas) in enumerate(FAMILIES) for a in areas}


def area_of(module: str) -> str:
    parts = module.split(".")
    return parts[1] if len(parts) > 1 else "(root)"


def family_of(area: str) -> int:
    return AREA_TO_FAMILY.get(area, len(FAMILIES))  # last index = machinery


def parse_list100(path: Path) -> list[tuple[str, str, list[str]]]:
    """Minimal parser for docs/100.yaml: (number, title, decls) for entries with `decl:` or a `decls:` list."""
    entries: dict[str, list] = {}
    num = None
    in_decls = False
    for line in path.read_text().splitlines():
        if m := re.match(r"^(\d+[a-z]?):\s*$", line):
            num, in_decls = m.group(1), False
            entries[num] = [None, []]
        elif num is None:
            continue
        elif m := re.match(r"^\s+title\s*:\s*(.+?)\s*$", line):
            entries[num][0], in_decls = m.group(1), False
        elif m := re.match(r"^\s+decl\s*:\s*(\S+)\s*$", line):
            entries[num][1].append(m.group(1))
            in_decls = False
        elif re.match(r"^\s+decls\s*:\s*$", line):
            in_decls = True
        elif in_decls and (m := re.match(r"^\s+-\s*(\S+)\s*$", line)):
            entries[num][1].append(m.group(1))
        else:
            in_decls = False
    return [(n, t, d) for n, (t, d) in entries.items() if t and d]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--artifact", type=Path, required=True)
    ap.add_argument("--list100", type=Path)
    ap.add_argument("--out", type=Path, default=Path(__file__).resolve().parent.parent / "web/preview/data.js")
    ap.add_argument("--commit", default="", help="Mathlib commit sha, for the caption")
    ap.add_argument("--niter", type=int, default=1500)
    ap.add_argument("--reuse-layout", action="store_true",
                    help="take positions from the existing --out file (same modules) instead of re-running the layout")
    args = ap.parse_args()

    # --- declarations per module -------------------------------------------------------------
    kinds: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
    decl_module: dict[str, str] = {}
    modules: list[str] = []
    with (args.artifact / "api.jsonl").open() as f:
        for line in f:
            d = json.loads(line)
            if "n" in d:
                kinds[d["m"]][d["k"]] += 1
                decl_module[d["n"]] = d["m"]
            elif "mod" in d and d["mod"] != "Mathlib":
                modules.append(d["mod"])
    idx = {m: i for i, m in enumerate(modules)}

    # --- direct imports (dependency -> importer); drop the synthetic `Mathlib` root ----------
    edges = set()
    for m in re.finditer(r'^\s*"([^"]+)"\s*->\s*"([^"]+)";', (args.artifact / "import_graph.dot").read_text(), re.M):
        a, b = m.group(1), m.group(2)
        if a in idx and b in idx and a != b:
            edges.add((idx[a], idx[b]))
    edges = sorted(edges)
    trans = json.loads((args.artifact / "imports.json").read_text())

    # --- named results: Wikidata/Stacks crossrefs and the 100-theorems list ------------------
    xref = collections.Counter()
    xref_names: dict[str, list[str]] = collections.defaultdict(list)
    cr_path = args.artifact / "crossrefs.json"
    if cr_path.is_file():
        for e in json.loads(cr_path.read_text())["entries"]:
            if e["module"] in idx:
                xref[e["module"]] += 1
                if len(xref_names[e["module"]]) < 8:
                    xref_names[e["module"]].append(e["decl"])
    landmarks = []
    if args.list100 and args.list100.is_file():
        for num, title, decls in parse_list100(args.list100):
            # one marker per entry, at the first declaration that lives in Mathlib (others may be in Archive)
            decl = next((d for d in decls if decl_module.get(d) in idx), None)
            if decl:
                landmarks.append({"n": num, "t": title, "d": decl, "m": idx[decl_module[decl]]})

    # --- layout: FR on imports + one virtual hub per area -------------------------------------
    areas = sorted({area_of(m) for m in modules})
    area_idx = {a: i for i, a in enumerate(areas)}
    n = len(modules)
    g = ig.Graph(n=n + len(areas), edges=[*edges, *((i, n + area_idx[area_of(m)]) for i, m in enumerate(modules))])
    g.es["w"] = [1.0] * len(edges) + [0.35] * n
    t0 = time.time()
    if args.reuse_layout:
        old = json.loads(args.out.read_text().removeprefix("window.ATLAS_DATA = ").rstrip().rstrip(";"))["modules"]
        pos = {m: (x, y) for m, x, y in zip(old["name"], old["x"], old["y"])}
        missing = [m for m in modules if m not in pos]
        if missing:
            raise SystemExit(f"--reuse-layout: {len(missing)} modules have no stored position, e.g. {missing[:3]}")
        lay = np.array([pos[m] for m in modules], dtype=float)
    else:
        lay = np.array(g.layout_fruchterman_reingold(weights="w", niter=args.niter, grid="nogrid").coords)[:n]
    secs = time.time() - t0
    lay -= lay.mean(axis=0)
    lay /= np.abs(lay).max()
    lay = np.round(lay * 1000, 1)

    total = {m: sum(kinds[m].values()) for m in modules}
    data = {
        "commit": args.commit,
        "families": [name for name, _ in FAMILIES] + [MACHINERY],
        "areas": [{"name": a, "family": family_of(a)} for a in areas],
        "modules": {
            "name": modules,
            "area": [area_idx[area_of(m)] for m in modules],
            "x": lay[:, 0].tolist(),
            "y": lay[:, 1].tolist(),
            "decls": [total[m] for m in modules],
            "thm": [kinds[m]["thm"] for m in modules],
            "def": [kinds[m]["def"] for m in modules],
            "trans": [trans.get(m, 0) for m in modules],
            "xref": [xref[m] for m in modules],
        },
        "xrefNames": {str(idx[m]): v for m, v in xref_names.items()},
        "edges": [v for e in edges for v in e],
        "landmarks": landmarks,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text("window.ATLAS_DATA = " + json.dumps(data, separators=(",", ":")) + ";\n")
    print(f"modules={n} edges={len(edges)} areas={len(areas)} landmarks={len(landmarks)} "
          f"decls={sum(total.values())} layout={secs:.1f}s -> {args.out} ({args.out.stat().st_size / 1e6:.2f} MB)")


if __name__ == "__main__":
    main()
