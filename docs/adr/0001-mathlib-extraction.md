# ADR 0001: Extracting Mathlib on a free GitHub runner

- **Status:** open. Fill in from the `spike-mathlib` run (M0, PLAN.md §11).
- **Date:** 2026-12-10 (opened)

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

Copy these from the run summary or `report-<ref>/metrics.json`.

| | v4.36.0 | newest master-* |
|---|---|---|
| Run URL | | |
| Mathlib commit / toolchain | fc4f59e5 / v4.36.0 | |
| Job time (start → end of extraction) | | |
| `lake exe cache get` time | | |
| `.lake` size, `.olean.private` count | | |
| Peak RSS | | |
| Min free disk during extraction | | |
| Modules / constants / nodes / edges | | |
| Type / value edges | | |
| Axioms (sanity) | | |
| Archive roots extracted? Theorems100 nodes | | |
| api.jsonl names missing / folded / transparent | | |
| Verdict | | |

## Decision

To decide after the run, from PLAN.md §11 M0 (thresholds: job ≤ 60 min, RSS ≤ 13 GiB, free disk ≥ 1 GiB,
value edges present, name-set difference explained). Choose one:

1. **Free runner is enough.** Proceed to M1 as planned.
2. **Free runner with mitigation.** Free more disk, stream the output, or fix the `transMemo` memory.
3. **Statement-only fallback** (`ATLAS_EDGES=type`, to be added in M1). Use it if proof bodies cannot be loaded from the cache.
4. **Larger runner** (needs an organisation on GitHub Team) or a **self-hosted runner**.

## Consequences

To fill in.
