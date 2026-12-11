# `atlas-raw/1`: the extractor output contract

`atlas-extract` (extractor v1, [`extractor/Main.lean`](../extractor/Main.lean)) writes one directory
per run. This file is the full contract; the header of `Main.lean` is a summary of it. Where it
differs from [PLAN.md](../PLAN.md) §4/§5, see [Deviations from PLAN.md](#deviations-from-planmd).
Validated on Lean v4.36.0; calls that may change between toolchains are marked
`[toolchain-sensitive]` in `Main.lean`.

```
atlas-extract OUT_DIR MOD1 [MOD2 ...]            # e.g. atlas-extract out Init Std Lean
lake env atlas-extract out Mathlib Archive Counterexamples
lake env lean --run Main.lean OUT_DIR MOD...      # fallback run mode: same output, about 9x slower
```

## Files

All files are UTF-8 with LF line ends. Ids are dense integers from 0. Module id `i` is the index in
`env.header.moduleNames` (import order at the private olean level). Node ids follow module order,
then each module's `constNames` order. A constant listed by several modules (Lean realizes some on
demand, e.g. `dite.congr_simp`) belongs to the first module only.

**Completion and determinism.** Before importing, the extractor deletes `OUT_DIR/unit.json` and
`summary.json` (and the M0 files `edges.jsonl`, `transparent.txt` before writing). `unit.json` is
written last, through a temporary file and a rename, so its presence means the run finished
writing every other file. Every file except `unit.json` is byte-identical across runs of the same
input (`rawcheck.py same` compares `unit.json` without `timing_ms`, `peak_rss_mb`, `slowest.by_ms`
and the per-entry `ms`).

### `unit.json`

Pretty-printed JSON object (do not rely on its key order).

| Key | Value |
|---|---|
| `schema` | `"atlas-raw/1"` |
| `package`, `repo`, `rev`, `tag`, `extractor_sha` | string or null, from `ATLAS_PACKAGE`, `ATLAS_REPO`, `ATLAS_REV`, `ATLAS_TAG`, `ATLAS_EXTRACTOR_SHA` |
| `deps` | `[{name, url, rev}]` from the `packages` of `$ATLAS_MANIFEST`, else `./lake-manifest.json`, else `[]`; `url`/`rev` null when not strings (path dependencies) |
| `toolchain` | `Lean.versionString`, e.g. `"4.36.0"` |
| `roots` | the module names given on the command line |
| `olean_level` | `"private"`, `"server"` or `"exported"` |
| `edges_mode` | `"all"` or `"type"` |
| `subterm_cap`, `max_depth` | the walk limits in effect |
| `counts` | see below |
| `timing_ms` | `{import, extract, write}`; `extract` excludes write time |
| `peak_rss_mb` | Linux `VmHWM` / 1024, or null elsewhere |
| `memo` | `{fold, node_ids, trans, trans_entries, node_expansions, trans_expansions}`: memo sizes and the total walk expansions of nodes and of transparent / shared-auxiliary constants |
| `sanity` | `{n_value_less_theorems, threshold, checked, ok}`; `checked` is false with `ATLAS_EDGES=type` (then `ok` is true); otherwise `ok = n_value_less_theorems ≤ threshold` |
| `slowest` | `{by_ms, by_subterms}`, each the top 20 `{name, ms, subterms, capped}`, descending. `ms` is the whole per-node processing; `subterms` counts the node's own walk expansions plus those of transparent / shared-auxiliary constants first walked for it |

`counts`: `modules`, `constants` (= members.tsv rows), `nodes`, `transparent`, `edges`, `axioms` (=
number of `axiomInfo` constants, which is what value-less theorems look like when proof bodies did
not load), `roles` (per role of members.tsv), `edges_side` `{type, value, both}`, `edges_pos`
`{explicit, implicit, inst_implicit, other}`, `capped_nodes`, `capped_transparent`, `uses_sorry`,
`struct_parents` (sum of `parents` lengths), `modules_with_title`, `repeated_const_entries`, and the
internal invariants `fold_cycles`, `dangling`, `tsv_escaped` (all 0).

### `summary.json`

Deterministic compatibility copy: `{lean_version, roots, olean_level, modules, constants,
transparent, nodes, edges, axioms}`. No timings.

### `modules.jsonl`

One object per module in id order, keys in this order:

- `i`, `name`, `pkg` (first name component: `Mathlib`, `Init`, `Std`, `Lean`, `Batteries`, `Archive`, ...)
- `n_const`: members.tsv rows of this module (so `sum(n_const) == counts.constants`)
- `doc_title`: string or null, see [Module titles](#module-titles)
- `imports`: `[[j, is_exported, is_meta]]`, one entry per distinct triple in import order (`import all`
  is not recorded). At `ATLAS_LEVEL=exported` imports of modules that did not load are dropped and
  ids are no longer in import order.

### `nodes.jsonl`

One object per node in id order, keys in this order: `i, name, [display_name], kind, m, range, sel,
has_doc, n_members, fl, dep, [parents]`.

- `name`: the kernel name (`Name.toString`, `«»` escapes kept, `_private.<Module>.0.` prefix kept). Unique.
- `display_name`: `privateToUserName(name)`, present only when it differs (private declarations).
- `kind`: `instance` for every instance (also a Prop-valued one), else `theorem`, `axiom`, `opaque`,
  `quot`, `def`, or for an inductive type `class`, `structure` or `inductive` (`constructor`,
  `recursor` are possible in principle, never observed).
- `m`: module id. `range`: `[l0, c0, l1, c1]` declaration range or null; `sel`: `[l, c]` start of the
  selection range or null (null together). Lines 1-based, columns 0-based code points.
- `has_doc`: a docstring exists (`findInternalDocString?`, includes builtin docs).
- `n_members`: members.tsv rows whose `rep_i` is this node (≥ 1, the node itself included).
- `fl`: exactly these 8 booleans, in this order:
  - `simp`: in the simp set in either direction (`@[simp]`, `@[simp ←]`, `@[simp↓]`), a `@[simp] def`
    (unfolded by simp), or a `scoped` simp entry
  - `private`: `isPrivateName`; `meta`: `isMarkedMeta`
  - `instance`: `isInstanceCore`, or a `scoped instance`
  - `prop_instance`: an instance that is a theorem, or whose type is `∀ …, C …` for a class `C` whose
    type ends in `Prop` (e.g. a `def` of type `Nonempty α`)
  - `class`: `isClass`; `structure`: `isStructure` (also true for structure classes)
  - `uses_sorry`: `sorryAx`'s node is among this node's type or value dependencies (after folding and
    pass-through). With `ATLAS_EDGES=type` it reflects the statement only.
- `dep`: null or `{to, since}` from `@[deprecated]` (`to` is a kernel name or null; it may be folded,
  transparent or absent).
- `parents`: present iff `fl.structure`: node ids of the `extends` parents (`getStructureParentInfo`,
  in order, subobject or not), mapped through folding, deduplicated, self excluded.

### `edges.tsv`

No header; `src_i TAB dst_i TAB side TAB pos`, one row per (src, dst) node pair, src ≠ dst, sorted
by (src_i, dst_i).

- `side = 1·[dst ∈ type deps] + 2·[dst ∈ value deps]` (1 statement only, 2 value only, 3 both).
- **Type deps**: the constants of the node's type.
- **Value deps**: the node's own value (definition, theorem, opaque), plus what its folded members
  contribute:
  - nothing from companions (recursor, `casesOn`, `noConfusion`, ...), matchers, projection
    functions and aliases;
  - nothing from members listed by another module than the node's (equation lemmas realized
    later, ...): their dependencies are not the node's and can lie outside its module's imports;
  - nothing from notation/autoParam helpers (`_aux_<Module>___macroRules_…`, `…___unexpand_…`,
    `._autoParam`, `_auto_N`: `Syntax` values), nor from unsafe members of a safe node
    (`X.ctorIdx._impl`);
  - only the statement of reserved-name members (`eq_N`, `eq_def`, `induct`, `congr_simp`,
    `splitter`, ...): their proofs are equation-compiler plumbing and which of them exist depends on
    later use;
  - value and statement of every other member (constructor field types, `D.toC`, aux lemmas, ...).
- **Mapping a used constant `u` to nodes**:
  - `u` is a node, or folds into the node being built: that node.
  - `u` is a **shared auxiliary** of another node: Lean caches abstracted proofs (`_proof_N`),
    simp-preprocessed lemmas (`_simp_N`) and `_cbv_eval_N` by type and reuses them across the
    declarations of a module, so the name says only who created it first. Its dependencies pass
    through as for a transparent constant. Exception: a `X._simp_N` whose value uses `X` (the
    simp form of `X` itself, e.g. `@[simp ←] theorem X`) stands for `X`.
  - `u` is another node's matcher (`f.match_N`, its equations and splitter): nothing, exactly like
    a node's own matcher.
  - `u` folds into any other node: that node.
  - `u` is transparent: the nodes reached from its type and value (memoised, cycle-guarded).
- `pos` ∈ {0 explicit, 1 implicit, 2 inst-implicit, 3 unknown}: the strongest (smallest) class over
  all occurrences in type and value. Each walk starts at 0:
  - application with constant head `c`: the head gets the current class `k`; argument `i` gets
    `max(k, b_i)`, where `b_i` is the binder of the i-th leading `∀` of `c`'s type (inst-implicit
    2, implicit / strict implicit 1, default 0; extra arguments get `k`);
  - application with another head: head and arguments at `k`;
  - `fun`: binder type at `max(k, 1)`, body at `k`; `∀`: domain and body at `k` (so a statement's
    instance hypotheses count as explicit); `let`: type at `max(k, 1)`, value and body at `k`;
    `.proj S`: `S` at `max(k, 1)`; metadata is transparent;
  - through a transparent or shared constant used at `k`: `max(k, class inside it)`.
  - **3 only from the fallback.** Each node has a budget of `ATLAS_SUBTERM_CAP` expansions for its
    type and value walks (each transparent constant has its own) and a depth limit
    `ATLAS_MAX_DEPTH`. When a node's walk, or the walk of a transparent / shared constant it passes
    through, runs out, the classes found so far may be weaker than the true ones, so **every edge
    of that node gets pos 3** and it counts in `capped_nodes` (`capped_transparent` counts the
    capped constants). The walk finds exactly `getUsedConstants`' set, so the edge set and sides
    never depend on the limits. Core: 0 capped at the default cap.
- `ATLAS_EDGES=type`: type deps only, all side 1.

### `members.tsv`

No header; 6 TAB-separated columns; every kernel constant exactly once, in module order, then
`constNames` order.

1. `constant_name` (kernel name)
2. `rep_i`: the node it is folded into, or `-1` iff transparent
3. `role`: `self`, `ctor`, `companion`, `projection`, `aux`, `alias` or `transparent`
4. `rule`: the merge rule that fired for this constant itself (its first step; `rep_i` is the end of
   the chain):
   - `self`; `ctor` (constructor → its inductive); `rec` (recursor → nearest name prefix, role
     companion); `proj` (projection function → its structure, role projection); `parent-proj` (the
     projection `D.toC` to a non-subobject parent, from `getStructureParentInfo`, role projection)
   - `companion:<s>` (role companion): `isAuxRecursor`/`isNoConfusion` constants, with `s` their
     normalised last component (`casesOn`, `recOn`, `brecOn`, `below`, `noConfusion`, ...); or a
     name `X.s` Lean generates for an inductive `X` (`ndrec`, `ndrecOn`, `noConfusionType`, `ofNat`,
     `toCtorIdx`, `ctorIdx`, `ctorElim`, `ctorElimType`, `below`, `ibelow`, `brecOn`,
     `binductionOn`, `sizeOf_spec`, `rec_N`, `below_N`, `brecOn_N`, `_sizeOf…`) or for a constructor
     (`injEq`, `inj`, `sizeOf_spec`, `elim`, `noConfusion`). A name rule applies only if the constant
     has no declaration range of its own or the range of its inductive/constructor, so human-written
     `Fin.ofNat` or `Bool.rec_eq` stay nodes.
   - `aux:match_` (matcher, role aux)
   - `aux:<code>` (role aux) for auxiliary names: `aux:macro_scopes`; the normalised internal last
     component (`aux:_proof_`, `aux:_simp_`, `aux:eq_`, `aux:_unsafe_rec`, `aux:_aux_`, ...); a
     prefix heuristic (`aux:proof_`, `aux:match_`, `aux:unsafe_`, `aux:grind_`); a reserved name
     (`aux:eq_def`, `aux:induct`, `aux:congr_simp`, `aux:splitter`, ...); `aux:internal_prefix`;
     `aux:num`
   - `prefix-range` (role aux): same declaration range as the nearest name prefix in the same
     module (deriving and `simps` output)
   - `alias` (role alias): a `@[deprecated]` definition or theorem whose value is `t`, `@t.{u…}` or
     the eta-expansion `fun x₁ … xₖ => t x₁ … xₖ`, folded into `t`'s node (non-deprecated aliases
     and specialisations such as `t 0` stay nodes)
   - a transparent constant keeps the rule of the step that found no node; `cycle`/`missing` are
     never observed.
   Normalisation: trailing `_<digits>` groups collapse to one `_` (`match_12` → `match_`,
   `_simp_1_2` → `_simp_`); `_aux_…` → `_aux_`.
5. `unsafe`: `unsafe` or empty (`ConstantInfo.isUnsafe`)
6. `m`: module id of the first module listing the constant

Folding into a name prefix only considers prefixes the constant's module can see (its own module or
one it imports), and stops at a `_private.M.0` prefix. So every edge and every fold stays inside the
source module's transitive imports (`rawcheck.py invariants` and `raw_report.py` check this at the
private level). TAB/LF/CR inside a field would be written as `\t`/`\n`/`\r` and counted in
`tsv_escaped` (never observed).

### Module titles

`doc_title` is taken from the module's first module doc (`/-! … -/`) that contains non-whitespace,
and only if that doc starts before the module's first node declaration; later docs are section
dividers (`/-! ### and -/`), not titles. Lines inside fenced code blocks (``` or ~~~) are ignored.
The title is the first level-1 ATX heading of that doc; else a heading (any level) on its first
non-blank line; else the first sentence of its first paragraph (the paragraph ends at a blank line,
a heading or a list item; the sentence ends after `.`, `?` or `!` followed by whitespace or the end).
A heading's closing `#` run is removed only after whitespace (`# Notes on C#` keeps its `#`).
Whitespace runs collapse to one space; titles over 120 code points become the first 119 plus `…`.
Null without such a doc, and always null at `ATLAS_LEVEL=exported` (module docs live only in the
server/private oleans). Core: 913 of 2,419 modules have a title.

**Verso module docs.** In files with `set_option doc.verso true`, module docs are stored by
`versoModuleDocExt` and read with `getVersoModuleDoc?`, not `getModuleDoc?`. A module has one
kind or the other: Lean rejects mixing them. The same rules are applied to the parsed snippet
structure; the text is never re-parsed as Markdown, so a literal `#`, ```` ``` ```` or `~~~` in Verso
text cannot act as a heading or fence:
- **Which snippet:** the first non-blank one, only if it starts before the first declaration.
  An empty container (left by `{open}`) is blank; a code block is not.
- **Title:** its first level-0 section (`#`; Verso level n is Markdown level n+1) wins. Otherwise
  the first sentence of its first paragraph. Otherwise, when it has only sections, its first
  section.
- **First paragraph:** code blocks are skipped. A list contributes its first item's text without
  the marker; a block quote, its text. A paragraph without visible text (a lone footnote) is
  skipped.
- **Section titles:** a closing `#` run after whitespace is dropped, as for Markdown.
- **Inline text:** code keeps its backticks (a CommonMark code span); math becomes `$…$` or
  `$$…$$`. Emphasis, links and roles keep only their text, images their alt text, and footnotes
  are dropped. Escapes are resolved by the Verso parser (`\#` → `#`).

Between the v4.36.0 tag and `master-2026-12-11`, Mathlib turned this on in about 2,500 files.
Before this rule, those 2,556 modules lost their title.

## Environment variables

| Variable | Meaning |
|---|---|
| `ATLAS_LEVEL` | `private` (default), `server` or `exported`: olean level to import. `server`/`exported` are diagnostics: proof bodies of module-system files vanish |
| `ATLAS_EDGES` | `all` (default) or `type`: statement edges only. Saves time (about 3x faster extraction on core), not memory (about 8% less RSS); the value-less-theorem sanity check does not apply |
| `ATLAS_SUBTERM_CAP` | per-node walk budget (default 1,000,000; 0 = no expansion: only declarations whose type and value are bare constants keep real positions) |
| `ATLAS_MAX_DEPTH` | expression depth at which the walk gives up (default 10,000; stack guard) |
| `ATLAS_MAX_AXIOMS` | sanity threshold for value-less theorems / axioms (default 1,000) |
| `ATLAS_PROGRESS_EVERY` | progress line on stderr every N modules (default 500; 0 = none) |
| `ATLAS_PACKAGE`, `ATLAS_REPO`, `ATLAS_REV`, `ATLAS_TAG`, `ATLAS_EXTRACTOR_SHA` | copied into `unit.json` |
| `ATLAS_MANIFEST` | `lake-manifest.json` for `unit.json` `deps` (default `./lake-manifest.json` if present) |

Any other value of `ATLAS_LEVEL`/`ATLAS_EDGES`, or a non-natural number, exits 2 before anything is touched.

## Exit codes and output

| Code | Meaning | Outputs |
|---|---|---|
| 0 | ok | all, `unit.json` last |
| 1 | usage (no output directory or no module) | none |
| 2 | bad environment variable, unreadable or unparsable manifest | none |
| 3 | proof bodies are missing: the sanity check failed (more value-less theorems/axioms than `ATLAS_MAX_AXIOMS`) | all written, `unit.json` with `sanity.ok = false` |
| 3 | proof bodies are missing: the import failed because `.olean.private`/`.olean.server` files are absent. Lean 4.36 reads them for every module-system file at every `ATLAS_LEVEL`, so `ATLAS_EDGES=type` cannot work around a cache without private oleans; rebuild or re-fetch the oleans | none (no `unit.json`) |
| 4 | any other runtime failure (unknown module, I/O error, output path not usable) | incomplete, no `unit.json` |

stdout: one line `modules= constants= transparent= nodes= edges= axioms= import_ms= extract_ms=
write_ms= capped= aliases=`. stderr: `[atlas-extract] imported …`, `folded N constants into M nodes
(K repeated constNames entries skipped)`, a progress line every `ATLAS_PROGRESS_EVERY` modules
(`modules M/N nodes i/n edges E transMemo T (X entries) rss_mb R|n/a`), and failure diagnoses.

## Reference numbers (Lean core, v4.36.0)

`atlas-extract out Init Std Lean` on an Apple M5: 2,419 modules, 212,552 constants, 90,329 nodes,
34,568 transparent, 2,115,835 edges (side: 87,223 type-only, 1,468,107 value-only, 560,505 both;
pos: 1,330,050 explicit, 281,639 implicit, 504,146 inst-implicit, 0 unknown), 12 axioms, 523
aliases, 0 capped; about 10 s and 1.45 GB RSS. The golden file
`extractor/test/expected/core-counts.v4.36.0.json` holds every count; the toy package
`extractor/test/Toy` (45 cases, `extractor/test/run_toy.sh`) pins the fold, flag, edge and title
rules.

## Known limitations

Tracked as expected failures (`KNOWN_ISSUES` in `extractor/test/check_toy.py`):

- K1: structural-recursion helpers `X.brecOn.go` / `X.brecOn.eq` are range-less nodes (core: 460).
- K2: `deriving Inhabited` helpers `instInhabitedX.default` are range-less nodes (core: 781).
- K3: enum lemmas `X.ofNat_ctorIdx` are range-less nodes (core: 32).
- K4: a private `eq_def` / match `splitter` realized for a public, non-exposed definition is a node.
- K5: private auxiliaries of public declarations (`_private.M.0.f._proof_1`, `…f.match_1.eq_1`) are
  transparent instead of folded (their dependencies still pass through; most of core's 34,568
  transparent constants).
- K6: a user declaration whose last component starts with `proof_`, `match_`, `unsafe_` or `grind_`
  becomes transparent (core: `proof_irrel`, `proof_irrel_heq`, 19 `grind_*` syntax declarations).

## Deviations from PLAN.md

PLAN.md §4/§5 was written before the implementation; this file is authoritative for
`atlas-raw/1`. Differences:

| PLAN.md | atlas-raw/1 | Why |
|---|---|---|
| §4 `members.tsv` has 4 columns, roles without `transparent` | 6 columns (+ `unsafe`, `m`); role `transparent` with `rep_i = -1` | the `api.jsonl` name-set reconciliation needs `unsafe` and the module of transparent constants, whose module cannot be derived from `rep_i` |
| §4 `nodes.jsonl` without `display_name`, `parents` | `display_name` only when it differs from `name`; `parents` for structures | most names are not private; `parents` gives the STRUCT edges of §6.1 |
| §4 `pos` 3 = "head/other" | 3 = unknown (cap/depth fallback only); a head constant gets its application's class, as in the validated reference walk | a statement's head constant is what it is about (pos 0) |
| §4 `unit.json` keys | extra `roots`, `olean_level`, `edges_mode`, `subterm_cap`, `max_depth`, `memo`, `sanity.checked`, `slowest.by_ms/by_subterms` | diagnostics for the M1 acceptance run |
| §5 v1.3 `uses_sorry` = the value mentions `sorryAx` | also covers the statement | a `sorry` in a statement is as relevant |
| §5 v1.3 `layer` flag | not in atlas-raw/1 | derived in the pipeline (M2) from the module's package (`pkg`) and `fl.meta`; the extractor has no layer table |
| §5 v1.4 exit 3 when private oleans are missing | exit 3 has two cases (sanity failure with outputs; failed import without outputs); see the exit codes | Lean 4.36 cannot import module-system files without their `.olean.private` at any level |
| §5 v1.5 `ATLAS_EDGES=type` as a memory emergency mode | saves time, not memory (about 8% less RSS on core); a memory cut needs `ATLAS_LEVEL=exported` too (exit 0 with type mode, no sanity check) | most memory is the imported environment itself |
| §5 v1.6 fallback run mode "about 2x the time" | about 9x slower on Init (35 s vs 5 s), identical output | measured |
| §5 core numbers (90,825 nodes, 2,093,457 edges) | 90,329 nodes, 2,115,835 edges | v1 folding fixes (aliases, repeated constNames, final representatives, cached auxiliaries, human-written companion names, parent projections, member contributions) |
| §3 `extractor/AtlasExtract/{Merge,…}.lean`, `test/expected/toy.json` | one `Main.lean`; `test/expected/toy/` (snapshot directory) and `core-counts.<toolchain>.json` | kept as a single file for now |
| `summary.json` (M0) with `import_ms`/`extract_ms` | no timings (deterministic); timings are in `unit.json` `timing_ms` | `summary.json` must be byte-identical across runs |
