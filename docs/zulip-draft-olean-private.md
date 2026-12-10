# Draft: Lean Zulip question (#mathlib4), not yet posted

**Topic:** Will `lake exe cache get` keep shipping `.olean.private`?

> Hi all! I'm building a continuously updated, declaration-level dependency map of Mathlib
> (every theorem/definition as a node, statement and proof dependencies as edges, rebuilt
> daily from the `master-YYYY-MM-DD` tags). The extractor imports Mathlib from the cache with
> `importModules … (level := .private)` and walks `env.constants`; no rebuild of Mathlib.
>
> Proof-level edges only exist because the cache currently packs `.olean.private` (`Cache/IO.lean`
> lists it as optional). With only the public olean data, theorems of module-system files look like
> axioms and almost all proof dependencies disappear: on Lean core, value edges drop from 1.45M to about 100k.
>
> Two questions:
> 1. Is shipping `.olean.private` in the cache something we can rely on long-term, or could it
>    become opt-in or be dropped to save bandwidth?
> 2. Is there a recommended way for downstream tools to get proof bodies if it does change?
>
> Happy to share the data (Parquet, Apache-2.0) and coordinate with the people working on
> leanviz / Tau Ceti / the Mathlib Initiative so we don't duplicate effort.
