# Where does the axiom of choice enter?

Lean's logic adds three axioms to its type theory: `propext`, `Quot.sound` and `Classical.choice` (which also
gives the law of excluded middle). This analysis finds, for every theorem, whether and **how** choice enters,
and ranks single lemmas by how many theorems would become choice-free if that lemma were re-proved without it.

| File | What |
|---|---|
| `constdump/` | Lean program: dumps every constant and its dependencies with exactly the rules of `#print axioms` (`Lean.CollectAxioms`): axiom → itself; def/theorem/opaque → type + value; ctor/recursor → type; inductive → type + constructors. Also flags human-written constants. |
| `blame.py` | numpy + igraph: classical set, essential vs proof-only split, blame paths, dominator ranking, per-area table, origins of essential uses, validation sample. |
| `check_axioms.py` | compares the verdicts on the sample with Lean's own `#print axioms` output. |
| `../../.github/workflows/choice.yml` | runs all of it on Mathlib on GitHub (`gh workflow run choice`). |

## Method

1. **Classical** = `Classical.choice` is reachable in the constant graph. This is what `#print axioms` lists.
   The atlas map's folded node graph is *not* suitable: folding helpers into parents creates paths Lean does not have
   (41% false positives on core), so this uses the unfolded constant graph.
2. **Essential vs proof-only.** Choice reaches a theorem's statement through choice-built *data* (reachable from
   `Classical.choice` through non-theorem constants only; Lean abstracts proofs inside definitions into `_proof_N`
   theorems, which separates data from proofs), or only through *proofs* somewhere. The second kind is classical
   reasoning, removable in principle when the propositions involved are decidable.
3. **Dominators.** In the reversed graph rooted at `Classical.choice`, L dominates T iff every route by which choice
   reaches T passes through L. Re-proving L with no classical input then makes T choice-free; `gain(L)` counts the
   human-written theorems L dominates. Candidates are theorems whose statement is choice-free (only the proof is not).
   Pure-logic statements with high gain (only connectives in the type) are listed separately: they are most likely
   classical principles that cannot be re-proved.

Caveats: `gain` assumes L can be re-proved with no classical input at all (sometimes L's own inputs must be re-proved
first; the natural extension is choosing the best *set* of k lemmas). Lean and Mathlib are classical by design and
choice inside proofs does not affect computation, so this is a map and an optional clean-up list, not a bug list.
"Human-written" uses Lean's `isInternalDetail` plus generated-lemma patterns; on Lean core it matches the atlas
extractor's fold roles to within 0.7%.

## Run locally on Lean core (no downloads)

```bash
cd analysis/choice/constdump && lake build && ./.lake/build/bin/constdump ../../../.cache/choice-core Init Std Lean
cd .. && ../../pipeline/.venv/bin/python blame.py --dump ../../.cache/choice-core --out ../../.cache/choice-core-out \
  --roots Init Std Lean --lean-header 'import Lean\nimport Std'
(cd ../../.cache/choice-core-out && lean --json Check.lean > axioms.jsonl) && python3 check_axioms.py ../../.cache/choice-core-out
```

Lean core, v4.36.0 (2026-12-10): 47,859 human-written theorems, 26,037 (54%) depend on choice; 86% of those reach it
through `Classical.propDecidable` ("every proposition is decidable"), under 2% through choosing witnesses; 89% use
choice only inside proofs. Top target: re-proving the private lemma `Nat.le_of_isPowerOfTwo_of_lt_two_mul` frees 743
theorems (it sits in a proof inside `HashMap.emptyWithCapacity`). A 300-theorem sample agrees 100% with `#print axioms`.
