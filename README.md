# math-atlas

An interactive, continuously updated map of everything formalized in Lean. Areas such as
Algebra and Topology are regions, Lean files are cities, and every definition and theorem is a dot,
connected by what it depends on. The map rebuilds daily from the newest Mathlib.

**Status: M1, extractor v1.** M0 showed that a free GitHub runner can extract all of Mathlib
([ADR 0001](docs/adr/0001-mathlib-extraction.md)). The extractor now writes the `atlas-raw/1`
format; its Mathlib-scale acceptance run (`spike.yml`) is next. See [PLAN.md](PLAN.md) for the full
design and roadmap.

## Layout

| Path | What |
|---|---|
| [`extractor/`](extractor/) | `atlas-extract`, a Lean 4 metaprogram (depends only on `Lean`) that loads prebuilt `.olean` files and writes every human-written declaration plus typed dependency edges in the `atlas-raw/1` format (below) |
| [`pipeline/`](pipeline/) | Python 3.13 (`uv`) package that will turn the raw output into Parquet snapshots and web bundles (M2) |
| [`scripts/`](scripts/) | `raw_report.py` (checks one extraction: M0/M1 acceptance, format integrity, exact name-set check against Mathlib's `api.jsonl`; `m0_report.py` is the old name and still works), `bench_graph.py` (cone and route benchmark on `edges.tsv`; needs numpy and scipy), `archive_import_graph.py` (keeps Mathlib's daily declaration lists past their 90-day expiry), `build_module_map.py` (data for the module-level preview) |
| [`web/preview/`](web/preview/) | interactive module-level map of Mathlib (files sized by declarations, linked by imports); serve with `python3 -m http.server 8791 --directory web/preview` |
| [`.github/workflows/`](.github/workflows/) | `ci.yml` (extractor build, golden toy test, determinism, invariants, golden core counts), `spike.yml` (Mathlib extraction on the free runner: M0/M1 acceptance report, which fails the job if a check fails, + benchmark), `history.yml` (daily archive) |
| [`prototype/`](prototype/) | frozen research prototype the extractor was grown from |
| [`docs/`](docs/) | the [`atlas-raw/1` contract](docs/atlas-raw-1.md), decision records and drafts |

## Try the extractor locally (no Mathlib needed)

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in `extractor/lean-toolchain`.

```bash
cd extractor && lake build
./.lake/build/bin/atlas-extract ../.cache/core Init Std Lean     # about 10 s, 1.45 GB RSS on an M5
# modules=2419 constants=212552 transparent=34568 nodes=90329 edges=2115835 axioms=12 import_ms=… capped=0 aliases=523
```

Check the output and benchmark cones and routes on it (from the repo root):

```bash
python3 scripts/raw_report.py --raw .cache/core --out .cache/core-report        # stdlib only
cd pipeline && uv run python ../scripts/bench_graph.py --raw ../.cache/core --out ../.cache/core-report
```

`raw_report.py` also takes `--meta DIR` (the spike's `info.env` and `time.txt`), `--api api.jsonl`
with `--api-roots` (module roots to reconcile, default `Mathlib`), `--tarball raw.tar.zst` and
`--strict` (exit 1 if a check fails). Without `uv`, `pip install numpy scipy` into a venv works too.
The extractor's own tests run without Mathlib as well: `bash extractor/test/run_toy.sh` (toy package,
45 fold/flag/edge/title cases and the exit codes) and `python3 extractor/test/rawcheck.py
invariants|same|golden …` (what `ci.yml` runs on Lean core).

Against Mathlib, from a Mathlib checkout with its cache (`lake exe cache get`):

```bash
lake env /path/to/math-atlas/extractor/.lake/build/bin/atlas-extract out Mathlib Archive Counterexamples
```

The extractor must be built with the same Lean toolchain as the Mathlib checkout. On GitHub,
`gh workflow run spike-mathlib` does all of this on a free runner and puts both reports in the run
summary.

## Output: `atlas-raw/1`

One directory per run. Ids are dense integers from 0: modules in import order, nodes in module
order and then declaration order. Every file except `unit.json` is byte-identical across runs.

| File | Content |
|---|---|
| `unit.json` | deleted at the start and written last, so its presence means the run completed: provenance (`package`, `repo`, `rev`, `tag`, `extractor_sha`, `deps` from `lake-manifest.json`), toolchain, roots, olean level, counts, `timing_ms`, `peak_rss_mb` (Linux), `sanity`, the 20 slowest and largest declarations |
| `modules.jsonl` | `{i, name, pkg, n_const, doc_title, imports: [[j, is_exported, is_meta]]}` |
| `nodes.jsonl` | `{i, name (kernel name), display_name (only if private), kind, m, range, sel, has_doc, n_members, fl: {simp, private, meta, instance, prop_instance, class, structure, uses_sorry}, dep, parents (structures only)}` |
| `edges.tsv` | `src dst side pos`, sorted, one row per node pair: side 1 type, 2 value, 3 both; pos 0 explicit, 1 implicit, 2 instance-implicit, 3 unknown (every edge of a node whose walk hit the subterm cap); every edge stays inside the source module's imports |
| `members.tsv` | `constant rep_i role rule unsafe m`: every kernel constant once, with the node it was folded into (`-1` = transparent) and the rule that fired |
| `summary.json` | small deterministic copy of the main counts (golden-file check in CI) |

The exact definitions (folding rules, which member bodies count as value edges, flags, module
titles), environment variables (`ATLAS_LEVEL`, `ATLAS_EDGES`, `ATLAS_SUBTERM_CAP`, …), exit codes
(3 = proof bodies missing, 4 = other runtime failure) and the deviations from PLAN.md are in
[`docs/atlas-raw-1.md`](docs/atlas-raw-1.md); the header of [`extractor/Main.lean`](extractor/Main.lean)
summarises them.

## Licence

Code: Apache-2.0 ([LICENSE](LICENSE)). Extracted data is derived from the upstream Lean libraries
(Mathlib, Lean core, Batteries, …; Apache-2.0, © their authors).
