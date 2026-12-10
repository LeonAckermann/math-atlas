# math-atlas

An interactive, continuously updated map of everything formalized in Lean. Areas such as
Algebra and Topology are regions, Lean files are cities, and every definition and theorem is a dot,
connected by what it depends on. The map rebuilds daily from the newest Mathlib.

**Status: M0 spike.** We are measuring the real Mathlib extraction on a free GitHub runner.
See [PLAN.md](PLAN.md) for the full design and roadmap.

## Layout

| Path | What |
|---|---|
| [`extractor/`](extractor/) | `atlas-extract`, a Lean 4 metaprogram (depends only on `Lean`) that loads prebuilt `.olean` files and writes every human-written declaration plus typed dependency edges as JSONL |
| [`pipeline/`](pipeline/) | Python 3.13 (`uv`) package that will turn the raw output into Parquet snapshots and web bundles (M2) |
| [`scripts/`](scripts/) | `m0_report.py` (spike measurements + exact name-set check against Mathlib's `api.jsonl`), `archive_import_graph.py` (keeps Mathlib's daily declaration lists past their 90-day expiry), `build_module_map.py` (data for the module-level preview) |
| [`web/preview/`](web/preview/) | interactive module-level map of Mathlib (files sized by declarations, linked by imports); serve with `python3 -m http.server 8791 --directory web/preview` |
| [`.github/workflows/`](.github/workflows/) | `ci.yml` (extractor build + golden counts), `spike.yml` (M0 measurement), `history.yml` (daily archive) |
| [`prototype/`](prototype/) | frozen research prototype the extractor was grown from |
| [`docs/`](docs/) | decision records and drafts |

## Try the extractor locally (no Mathlib needed)

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in `extractor/lean-toolchain`.

```bash
cd extractor && lake build
./.lake/build/bin/atlas-extract ../.cache/core Init Std Lean
# modules=2419 constants=212738 transparent=34568 nodes=90825 edges=2093457 axioms=12 ...
```

Against Mathlib, from a Mathlib checkout with its cache (`lake exe cache get`):

```bash
lake env /path/to/math-atlas/extractor/.lake/build/bin/atlas-extract out Mathlib
```

The extractor must be built with the same Lean toolchain as the Mathlib checkout.

## Licence

Code: Apache-2.0 ([LICENSE](LICENSE)). Extracted data is derived from the upstream Lean libraries
(Mathlib, Lean core, Batteries, …; Apache-2.0, © their authors).
