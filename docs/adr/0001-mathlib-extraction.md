# ADR 0001: Extracting Mathlib on a free GitHub runner

- **Status:** accepted: option 1, free runner is enough. Decided by the M0 thresholds in PLAN.md §11, all met with wide margins.
- **Date:** 2026-12-10

## Question

Can `atlas-extract` import all of Mathlib (with Archive and Counterexamples) from the
`lake exe cache get` oleans and write the full declaration graph, proof edges included, on a free
`ubuntu-latest` runner (4 vCPU, 16 GB RAM, 14 GB SSD)? Every **[projected]** number in PLAN.md
depends on this answer.

## Known before the spike (Lean core, Lean 4.36.0, Apple M5 16 GB)

- `Init Std Lean`: 2,419 modules, 212,738 constants → 90,825 nodes, 2,093,457 edges
  (645,756 type + 1,447,701 value). Takes 17–26 s with 1.2–1.4 GiB peak RSS, and two runs are byte-identical.
- With only the public olean data (`ATLAS_LEVEL=exported`): 83,628 axiom constants, against 12 with
  the private data, and value edges drop from 1,447,701 to 99,939. `axioms` in `summary.json` is therefore the
  sanity signal that proof bodies loaded.
- Projected for Mathlib: about 400–500k nodes, 8–12M edges, 6–8 GB RSS, 1–3 min extraction.

## Measurements

From [spike-mathlib run 48551924833](https://github.com/LeonAckermann/math-atlas/actions/runs/48551924833), 2026-12-10,
both cells on `ubuntu-latest` (Ubuntu 26.04 images `ubuntu26-20261129.15.1` and `ubuntu26-20261207.23.1`).

| | v4.36.0 | master-2026-12-10 |
|---|---|---|
| Mathlib commit / toolchain | fc4f59e5 / v4.36.0 | 4ff82958 / v4.37.0-rc2 |
| Job time (start → end of extraction) | 3.6 min | 4.2 min |
| `lake exe cache get` time | 72 s | 83 s |
| `.lake` size, `.olean.private` count | 7.3 GB, 9,255 | 7.6 GB, 9,330 |
| Extraction wall time (import + extract) | 69.5 s (3.2 s + 65.3 s) | 59.0 s (3.2 s + 55.0 s) |
| Peak RSS | 7.58 GiB | 7.94 GiB |
| Min free disk during extraction | 97.3 GiB | 96.4 GiB |
| Modules / constants | 11,245 / 813,246 | 11,407 / 838,053 |
| Nodes / edges | 416,101 / 13,314,216 | 424,110 / 13,605,414 |
| Type / value edges | 5,813,352 / 7,500,864 (56.3% value) | 5,922,661 / 7,682,753 (56.5% value) |
| Axioms (sanity: proof bodies loaded) | 12 | 12 |
| Archive roots extracted? Theorems100 nodes | yes, 130 | yes, 130 |
| api.jsonl names: node / folded / transparent / missing | 316,898 / 46,285 / 0 / 0 of 363,183 | 320,946 / 48,335 / 0 / 0 of 369,281 |
| Raw output artifact (tar.zst) | 75 MiB | 77 MiB |
| Verdict as run → after report fix | FAIL → PASS | FAIL → PASS |

The FAIL came from one check: 6 and 9 public names that api.jsonl does not list. All of them are congruence
lemmas that Lean generates on demand for reserved names (`Fin.mk.hcongr_3`, `Quotient.lift.congr_simp`,
`List.lookmap.go.match_3.congr_eq_1`, …). They are stored in whichever Mathlib module first needed them.
`scripts/m0_report.py` now classifies them (`RESERVED_CONGR`), and with that no extra name is unexplained.
The other checks passed in both cells.

## Decision

**Option 1: the free runner is enough. Proceed to M1 as planned.** The options considered were:

1. **Free runner is enough.** Proceed to M1 as planned.
2. **Free runner with mitigation.** Free more disk, stream the output, or fix the `transMemo` memory.
3. **Statement-only fallback** (`ATLAS_EDGES=type`). Use it if proof bodies cannot be loaded from the cache.
4. **Larger runner** (needs an organisation on GitHub Team) or a **self-hosted runner**.

## Consequences

- A full daily snapshot costs about 5 runner-minutes. RSS stays at about 8 of 16 GiB, and disk is no
  concern: Ubuntu 26.04 runners have about 97 GiB free after the cleanup step, not the 14 GB PLAN.md assumed.
  The `transMemo` memory fix and output streaming are no longer needed for M1.
- Proof bodies load from the public cache: `.olean.private` files are shipped, and only 12 axioms appear.
  The statement-only fallback stays a contingency, not a plan.
- Edges came out at about 13.5M, above the projected 8–12M. Nodes (about 420k) and RSS (about 8 GiB) match the
  projection. The web-side size budget (PLAN.md §6) should be re-checked against 13.5M edges in M2.
- Every api.jsonl name maps to one of our nodes or is folded into one, and nothing is "transparent". So
  Mathlib's own name list can serve as an independent completeness check in CI.

## Addendum (2026-12-11, M1 review)

Option 3 does not work in the case it was meant for. Lean 4.36 reads `.olean.server` and
`.olean.private` for every module-system file at every import level
(`readModuleDataPartsOfMod`), so with private oleans missing from the cache the import itself
fails, whatever `ATLAS_EDGES` or `ATLAS_LEVEL` say. `atlas-extract` then exits 3 without writing
anything (tested in `extractor/test/run_toy.sh`). Measured on core, `ATLAS_EDGES=type` saves time
(extraction about 3x faster), not memory (about 8% less RSS); only together with
`ATLAS_LEVEL=exported` does RSS halve. If private oleans ever stop shipping, the fallback is to
rebuild them, not type-only mode. See [docs/atlas-raw-1.md](../atlas-raw-1.md).
