# math-atlas: implementation plan

*Status: 2026-12-10. Tags: **[verified]** means measured locally or read from a primary source today. **[projected]** means extrapolated from Lean-core measurements and must be measured in M0. **[verify]** means unconfirmed.*

*How this plan was made: five research streams, three competing designs (MVP-first, pipeline-first, UX-first), a merge, and an adversarial review. The review's 16 issues, five of them major, are fixed in this version. Fixed spots are marked "(review fix)".*

**The idea.** A "Google Maps for formalized mathematics": one zoomable map of everything formalized in Lean. Areas such as Algebra and Topology are regions, Lean files are cities, and every definition and theorem is a dot. You can light up the connections: what a theorem rests on, what is built on it, and how two results are linked. The map rebuilds itself every day from the newest Mathlib, so you can watch mathematics grow.

## TL;DR

- **Data.** A small custom Lean metaprogram, `atlas-extract`, loads Mathlib's prebuilt `.olean` files and writes every human-written declaration with typed dependency edges. A working prototype is in [prototype/extractor/](prototype/extractor/). It was re-run today on Lean core with Lean 4.36.0: 212,738 constants become 90,825 nodes and 2.09M edges in 18 s, using 1.4 GB RAM. Projected for Mathlib: about 400–500k nodes and 8–12M edges, about 6–8 GB RAM.
- **Updates.** A GitHub Action runs daily on Mathlib's `master-YYYY-MM-DD` tag, which Mathlib creates every day at 10:00 UTC, and works in four steps:
  1. Run `lake exe cache get`.
  2. Extract.
  3. Run a Python pipeline (polars, igraph) to classify edges, tame hubs, compute layout and importance, and check the gates.
  4. Publish Parquet data and a static site.

  Free on a public repo. A failed run leaves yesterday's map live.
- **Viewer.** A static Vite, React and deck.gl 9.4 app with semantic zoom (areas → modules → declarations), stable positions, dependency and dependent "cones", routes between theorems, "new this week", and links to the docs and GitHub source.
- **Later.** Other Lean projects as islands next to Mathlib (FLT, PFR, Carleson, …, via Reservoir); a time slider; AI one-line summaries and semantic search.
- **MVP:** about 6 weeks for one developer (about 28 dev-days). **First step:** M0, a one-day spike to measure the real Mathlib extraction on a free GitHub runner (§14).

**Starting point.** The plan takes the **mvp_first** design as its spine: one Lean extractor, one Python pipeline and one static WebGL page, rebuilt daily on free GitHub infrastructure. Grafted onto it:
- From **ux_first**: typed edges, the atlas interaction model (cones, routes, cards, URLs), module titles and the two landmark scores.
- From **pipeline_first**: the operational discipline (no-secret extract jobs, gates, an atomic `latest` pointer, canary, dead-man switch) and its extraction-unit and reconciliation model for the wider ecosystem.

---

## 1. What we are building

**Product.** A public, static website plus an open dataset. Its parts:

1. **World view.** About 30 areas, taken from Mathlib's top-level folders and curated later. They hold about 10.5k module "cities", joined by aggregated dependency links.
2. **Zoomed in.** Every human-written declaration, about 400–500k [projected], appears as a dot at a position that stays put between daily updates. Only declarations that move to another file move, and they are animated.
3. **Connections on demand.**
   - Click a declaration to see its statement-level dependencies ("is about") and proof-level dependencies ("uses").
   - Light up its full **foundations** cone or its **consequences** cone across the map.
   - Ask for the **route** from A to B.
4. **Time.** "New in the last 7/30 days" now. A time slider comes later.
5. **Detail by linking out.** doc-gen4 docs, GitHub source at the exact commit and line range, leanviz, Loogle, LeanSearch.
6. **Open data.** Daily Parquet snapshots.
7. **Licensing and privacy** (review fix):
   - **Code:** Apache-2.0.
   - **Data:** "© upstream authors, Apache-2.0, derived from `<repo>@<sha>`". A generated `NOTICE` lists every upstream package with its revision and licence, read from `lake-manifest.json`.
   - **Privacy page:** no cookies or trackers. GitHub or Cloudflare keep their own access logs. Link-outs reach third-party sites only on click.

**Scope assumptions (recommended defaults):**

| Question | Default |
|---|---|
| Libraries in v1 | The `import Mathlib` closure: Mathlib, Batteries, Aesop, Qq, ProofWidgets, Plausible, ImportGraph, LeanSearchClient, plus Lean core. Mathlib's `Archive` and `Counterexamples` form a visible **"Showcase"** layer, home to the `Theorems100.*` landmarks. Core and Batteries form **"Bedrock"**, dimmed. Tactic and meta code (`Mathlib.Tactic.*`, `.Lean`, `.Util`, `.Linter`, `isMarkedMeta`) forms **"Machinery"**, hidden by default. |
| Node | One merged human-written declaration. Constructors, recursors, projections, `match_`/`proof_`/`eq_` helpers and the like are folded into their parent. Instances stay as nodes, and Prop-valued instances count as theorems (e.g. `instProperSpaceReal` is effectively Heine–Borel). |
| Edges | Store all merged edges, each with its **side** (statement/proof/both) and **argument position**. Classify at display time. Default lens: ABOUT ∪ USES, with plumbing (INFRA) hidden. |
| Cadence | Daily, from Mathlib's `master-YYYY-MM-DD` tag (created at 10:00 UTC; 280 tags since 2026-03-04 [verified]). `v4.X.0` tags become release snapshots. |
| Hosting | Static only, no backend. GitHub Pages + Releases until R2 (§8). |
| Repo | **Public, owned by a free GitHub organisation.** Public is the only way to get free 4 vCPU / 16 GB / 14 GB-SSD runners ([GitHub runners](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)). An organisation, not a personal account, because larger runners need an org on the Team plan; with an org, a bigger runner is a plan upgrade rather than a repo transfer that breaks the Pages URL (review fix). |
| Non-goals in v1 | Per-declaration doc pages, proof terms, a semantic search engine, 3D, mobile-first. |

## 2. Prior art and the gap we fill

| Project | What it is | Why it is not this |
|---|---|---|
| [import-graph](https://github.com/leanprover-community/import-graph) / the [Mathlib docs import graph](https://leanprover-community.github.io/mathlib4_docs/mathlib.html) | Module-level graph, refreshed daily | No declarations |
| [leanviz](https://github.com/keithadler/leanviz) (MIT) | Page per declaration, local neighbourhoods, treemap. Rebuilt weekly; 839,635 decls / 22.1M refs | No global network map; .NET olean reader |
| [Tau Ceti Explorer](https://github.com/CBirkbeck/tauceti-explorer) (Apache-2.0) | Galaxy metaphor, 913 landmarks + 8k items | Focused on roadmaps, not all of Mathlib |
| [LeanAtlas](https://github.com/VANvonZHANG/LeanAtlas), mathlib-star-map, mathical, … | One-off snapshots, often unlicensed | Stale; not hosted or continuously updated |
| [CloK-Lab MathlibGraph](https://huggingface.co/datasets/CloK-Lab/MathlibGraph) + [arXiv 2604.24797](https://arxiv.org/abs/2604.24797) | 308k decls / 8.4M edges, Feb 2026 | Frozen. Its key finding: **74.2% of edges are inserted by the elaborator**, and centrality ranks plumbing highest |
| [lean_scout](https://github.com/mathlib-initiative/lean_scout) / `mathlib-initiative/mathlib-const-dep` | 807k raw constants, re-uploaded with each Lean release | Untyped, unmerged, no source ranges |
| LeanGraph ([arXiv 2606.25363](https://arxiv.org/abs/2606.25363), CC BY 4.0) | Typed edges across 25 projects | Single snapshot from May 2026 |

**The gap.** No one offers a hosted, **continuously rebuilt, globally stable** map of every declaration, with typed and filtered connections, cones and routes, a "what's new" view, and open data. At least 8 visualizers appeared in 2026 and most are already stale. So the differentiators must be continuity and stability, not just another renderer.

**What we reuse:**
- Mathlib CI's `import-graph` artifact:
  - its `api.jsonl` (about 369k decls) for an exact name-set cross-check;
  - its daily copies (kept only 90 days) as free name-level history;
  - its `crossrefs.json` for Wikidata, Stacks and Kerodon links. That is better than the [crossref-exports](https://github.com/leanprover-community/crossref-exports) repo, which has no licence (review fix).
- `mathlib4/docs/{100,1000,overview,undergrad}.yaml` for landmarks and area anchors.
- `mathlib-const-dep` as an emergency data source and a monthly backfill.
- MathlibGraph and LeanGraph as validation benchmarks.
- LeanSearch v2 informalizations (Apache-2.0) to bootstrap and evaluate the informal layer.
- Link-outs instead of rebuilding doc pages or search.

## 3. Architecture overview and repo layout

```mermaid
flowchart LR
  subgraph GH["GitHub Actions — public repo, ubuntu-latest"]
    R["resolve: newest master-* tag<br/>skip if snapshots/index.json has it (unless force)"] --> X
    X["extract (contents: read, NO secrets)<br/>clone mathlib4@tag → lake exe cache get Mathlib Archive Counterexamples<br/>→ lake build --no-build (cache gate)<br/>→ build atlas-extract with Mathlib's lean-toolchain<br/>→ lake env atlas-extract raw/ Mathlib Archive Counterexamples"] -->|"artifact raw.tar.zst<br/>(atlas-raw/1)"| B
    P[("state.parquet of the snapshot_id<br/>named by snapshots/index.json")] --> B
    B["build (runs no Lean code)<br/>uv run atlas build: ingest → ledger → classify<br/>→ IDF/backbone → aggregate → layout(pinned)<br/>→ importance → bundle → GATES"] -->|pass| PUB
    B -->|fail| ISS["update tracking issue;<br/>site keeps last good snapshot"]
    PUB["publish (contents/pages: write)<br/>1 draft Release snap-DATE → 2 Pages deploy (app + last 30 bundles)<br/>→ 3 mark Release published → 4 append index.json"]
  end
  H["history (daily): archive Mathlib's api.jsonl<br/>artifact before its 90-day expiry"] -.-> B
  C["canary (weekly): extractor vs newest<br/>bump/v4.X.0 in mathlib4-nightly-testing"] -.-> X
  PUB --> U["Browser: deck.gl 9.4 + Web Workers<br/>(CSR graph, search)"]
  PUB --> D["Researchers: DuckDB / polars on Parquet"]
  PUB --> HC["healthchecks ping, status.json"]
```

```
math-atlas/
  LICENSE (Apache-2.0)  NOTICE (generated)  README.md  DATACARD.md  PRIVACY.md  renovate.json
  prototype/                           # exists today: research prototype (validated on Lean 4.36.0)
  contracts/atlas.schema.yaml          # tables, columns, enums, flag bits: single source of truth
  extractor/                           # Lean; depends on `Lean` only (grown from prototype/extractor)
    lakefile.toml  lean-toolchain(overwritten in CI)  Main.lean
    AtlasExtract/{Merge,Edges,Flags,ModuleDoc,Emit,Sanity}.lean
    test/Toy/  test/expected/{toy.json, core-counts.<toolchain>.json}
  pipeline/                            # Python 3.13 via uv; package name `atlas`
    pyproject.toml uv.lock .python-version
    src/atlas/{cli,ingest,ledger,lineage,areas,classify,weights,aggregate,layout,importance,bundle,diff,validate}.py
    src/atlas/config/{areas.yaml, plumbing.yaml, spotchecks.yaml}
    tests/ (fixtures generated from the Lean-core extraction)
  web/                                 # Vite + React + deck.gl
    src/{main.tsx, state/url.ts, data/{manifest,load,decode}.ts,
         workers/{graph,search}.worker.ts, map/{layers/*,lod.ts,palette.ts},
         panels/{Card,Cone,Route,Filters,About}.tsx}
    tests/{unit,visual}
  scripts/{free-disk.sh, resolve-ref.sh, backfill-first-seen.py}
  snapshots/index.json                 # committed by CI daily: the ONLY pointer to the last good snapshot
  .github/workflows/{snapshot.yml, history.yml, backfill.yml, ci.yml, canary.yml, prune.yml}
```

## 4. Data model

**Identity** (review fix):
- `uid = blake2b-64(kernel_name)` as int64, computed with `hashlib`.
  - Private declarations keep their full `_private.<Module>.0.` prefix. Many files share private names such as `aux`, and on core the user-facing names collided 95 times.
  - The package is **not** part of the key, so a declaration upstreamed from Mathlib to Batteries to core keeps its identity. The package is an attribute.
  - Only R3 units outside the `import Mathlib` closure use `(package, name)`.
- `display_name = privateToUserName(kernel_name)` is stored separately, for labels and search.
- `@[deprecated] alias` declarations whose value is just the target are **folded into the target** as members with role `alias`. They act as search aliases and lineage edges, not as dots.
- Hard gates: no duplicate uid, and no two live nodes share a slot.
- `entity_id` is a lineage id. It starts as the first uid and is carried through renames by the ledger.
- `id` is a dense int32 per snapshot, sorted by (package, module, slot).
- `snapshot_id = YYYY-MM-DD.<mathlib_sha7>`.

**`atlas-raw/1`: extractor output, one directory per *unit* (package, rev, toolchain, extractor_version):**

> Since M1 the authoritative contract is [docs/atlas-raw-1.md](docs/atlas-raw-1.md). This section is the original sketch, and that file's table "Deviations from PLAN.md" lists every difference. Examples: `members.tsv` has 6 columns plus the role `transparent`, `pos` 3 means "unknown (cap fallback)" rather than "head", and `layer` is derived in M2, not extracted.

```
unit.json      {schema, package, repo, rev, tag, toolchain, extractor_sha, deps:[{name,url,rev}] (lake-manifest),
                counts, timing_ms, peak_rss_mb, sanity:{n_value_less_theorems}}
modules.jsonl  {i, name, pkg, n_const, doc_title|null, imports:[[j, is_exported, is_meta]]}
nodes.jsonl    {i, name, kind, m, range:[l0,c0,l1,c1]|null, sel:[l,c]|null, has_doc, n_members,
                fl:{simp,private,meta,instance,prop_instance,class,structure,uses_sorry},
                dep:{to,since}|null}
edges.tsv      src_i  dst_i  side(1=type,2=value,3=both)  pos(0=explicit,1=implicit,2=inst-implicit,3=head/other)
members.tsv    constant_name  rep_i  role(self|ctor|companion|projection|aux|alias)  rule   # search aliases, lineage, replay
```
Lines in ranges are 1-based and columns are 0-based [verified]. Integer ids and TSV shrink edges about 5x compared with name-keyed JSONL; core JSONL was 176 MB.

**`atlas/1`: canonical Parquet (zstd, `use_content_defined_chunking=True`, pyarrow 26.0.1 [verified]); projected about 50–80 MB per snapshot:**

| Table | Key columns |
|---|---|
| `snapshot` | snapshot_id, tag, mathlib_sha, toolchain, extractor_sha, pipeline_version, edition, created_at |
| `packages` | pkg_id, name, repo_url, rev, layer (math, bedrock, machinery), license |
| `modules` | module_id, name, pkg_id, path, title, area_id, subarea_id, n_decls, x, y, r, first_seen |
| `imports` | src_module, dst_module, is_exported, is_meta |
| `nodes` | id, uid, entity_id, kernel_name, display_name, kind enum, module_id, line_start/end, flags u32 (append-only bits), deprecated_to, n_members, first_seen (null = before baseline), slot |
| `edges` | src, dst, side u8, pos u8, cls u8 {ABOUT, DEFINES, STRUCT, USES, INFRA, MIRROR}, w f32, backbone_rank u8 |
| `members` | constant_name, node id, role |
| `groups` | group_id, parent_id, level (1 area, 2 subarea), label, method {folder, curated, leiden}, color |
| `metrics` | id, indeg_about, indeg_uses, concept_score, summit_score, importance u8, min_zoom f32, ancestors_est |
| `module_edges` | src_module, dst_module, weight, n_edges |
| `external_links` | id, source {wikidata, stacks, kerodon, list100, list1000, overview, undergrad}, key |
| `diff` | from, to, uid, change {added, removed, renamed, moved, deprecated} |

**State ledger (`state.parquet`).** This is the only path-dependent state. It is carried from snapshot to snapshot, always loaded by the `snapshot_id` named in `snapshots/index.json` (§8), and holds:
- entities: uid, entity_id, name, module, slot, first_seen, last_seen, alias_of;
- module positions and radii;
- the hub list (hysteresis);
- edition id and layout parameters.

Losing it costs only stability. To recover, re-seed from any older Release.

**`atlas-web/1`: browser bundle.** It lives in `data/<snapshot_id>/`. Every file is gzip-compressed at rest. `decode.ts` checks for the gzip magic bytes `1f 8b` before piping through `DecompressionStream('gzip')`, because a host that sets `Content-Encoding: gzip` has already decompressed the file (review fix):

| File | Content | Size |
|---|---|---|
| `meta.json` | snapshot, areas (label, colour, centroid), enums, zoom bands, file list with sha256 | KB |
| `modules.arrow.gz` | x, y, r, area, n, title, path | ~0.2 MB |
| `module_edges.arrow.gz` | top-12 links per module | ~0.3 MB |
| `nodes.arrow.gz` | module_id u16, slot u16, kind u8, flags u8, importance u8, first_seen_day u16, hub_edges u16. No coordinates: the client computes them from module centre + slot | core 0.46 B/node [verified] → ~0.6 MB |
| `names.txt.gz` | names in node order (loaded after first paint) | core 4.6 B/name → ~2–2.5 MB |
| `adj.about.bin.gz`, `adj.defines.bin.gz`, `adj.uses.bin.gz` | CSR `Uint32 offsets[N+1], targets[E]` plus a parallel `Uint8 w[E]` (quantised IDF weight, used by routes; review fix). INFRA and hub edges excluded (counted in `hub_edges`) | core 0.79 B/edge + ~0.3–0.6 B/edge for weights → ~4–7 MB total [projected] |
| `adj.infra.bin.gz` | plumbing edges, only for the "include plumbing" toggle | lazy |

`data/latest.json` points to the current snapshot (review fix):
- GitHub Pages serves every file with `max-age=600` and the header cannot be changed, so the client fetches `latest.json?t=<epoch-minute>`.
- An Actions Pages deploy replaces the whole site, so each deploy re-unpacks the **last 30 bundles** (about 10 MB each, well under the 1 GB limit) from the Releases' `web.tar.zst`. Open tabs and recent `?at=` links keep working.

## 5. Extraction (Lean side)

**Approach.** Write our own extractor, `atlas-extract`, grown from the research prototype (`Main.lean`, 213 lines). It imports only `Lean`, so Mathlib's native code is never built. It loads Mathlib's prebuilt oleans at runtime.

Why not existing tools:
- jixia is on v4.29, ntp-toolkit on v4.24, and lean-training-data has been stale since 2025-12.
- doc-gen4 and import-graph have no declaration-to-declaration edges.
- `leanexport` dumps raw kernel terms with no module or range data.
- lean_scout const-dep is monthly, raw and untyped.

This is the same import-and-walk pattern Mathlib's own `export_crossrefs.yml` and `daily.yml` use on `ubuntu-latest` [verified].

**Lean 4.36 API calls used** [verified in toolchain sources]:
- `enableInitializersExecution`, then `importModules (loadExts := true) (level := .private)`.
- Iterate `env.header.moduleData[i].constNames`, which gives deterministic module order.
- `ConstantInfo.value? (allowOpaque := true)` and `Expr.getUsedConstants`.
- `findDeclarationRanges?`, `findInternalDocString?`.
- `isAuxRecursor`, `isNoConfusion`, `isMatcherCore`, `isReservedName`, `Name.isInternalDetail`.
- `getProjectionFnInfo?`, `isInstanceCore`, `isClass`, `isStructure`.
- `simpExtension.getState env |>.lemmaNames`, `isMarkedMeta`.
- `Linter.deprecatedAttr.getParam?`. It lives in the `Linter` namespace; the first build failed on bare `deprecatedAttr`.
- New in v1 (review fix):
  - `getModuleDoc? env mod : Option (Array ModuleDoc)` [verified: it compiled and ran]. Only about half of module docs start with `#`, so `doc_title` is the first Markdown heading, else the first sentence, else null.
  - `prop_instance := isInstanceCore env n && ci matches .thmInfo _`. In 4.36 Prop-valued instances compile to theorems [verified], so the `MetaM`-only `Meta.isProp` is unnecessary.
  - `getStructureParentInfo` for STRUCT (`extends`) edges.

**Code sketch** (prototype core, condensed; full file in [prototype/extractor/Main.lean](prototype/extractor/Main.lean)):

```lean
-- lakefile.toml: [[lean_exe]] name = "atlas-extract", root = "Main", supportInterpreter = true
import Lean
open Lean Meta

/-- The human-written node a constant is merged into (`none` = transparent). -/
partial def representative (env : Environment) (n : Name) : Option Name :=
  match env.find? n with
  | none => none
  | some ci => match ci with
    | .ctorInfo v => representative env v.induct                       -- ctor → inductive
    | .recInfo _  => (nearestExistingPrefix env n).bind (representative env)
    | _ =>
      if let some info := env.getProjectionFnInfo? n then              -- projection → structure
        match env.find? info.ctorName with
        | some (.ctorInfo cv) => representative env cv.induct
        | _ => some n
      else if isInductiveCompanion env n ci || isAuxName env n then     -- casesOn/below/brecOn/noConfusion,
        (nearestExistingPrefix env n).bind (representative env)        -- match_/proof_/eq_/induct/_unary, macro scopes
      else some n
-- `rep` additionally merges n into its name-prefix parent p when their DeclarationRanges are equal
-- (deriving handlers, simps/reassoc output nested under the source name).

/-- Representatives reachable from d; transparent constants pass their deps through. -/
partial def targets (d : Name) (visiting : NameSet := {}) : M NameSet := do
  if let some r ← rep d then return ({} : NameSet).insert r
  if let some s := (← get).transMemo[d]? then return s
  if visiting.contains d then return {}
  let some ci := (← getEnv).find? d | return {}
  let used := ci.type.getUsedConstants ++
              ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  let mut acc : NameSet := {}
  for u in used do
    if u != d then for t in (← targets u (visiting.insert d)) do acc := acc.insert t
  modify fun s => { s with transMemo := s.transMemo.insert d acc }
  return acc
-- per node n: tyDeps  = targets of constants in ci.type
--             valDeps = targets of constants in value(n) and in merged non-companion members
-- v1 change: emit side = 1·(t∈tyDeps) + 2·(t∈valDeps) instead of "value minus type".
-- v1 change: emit the kernel name (keeps `_private.<Mod>.0.`) plus display_name; the prototype
--            emits only `privateToUserName n`, which collided 95× on core (review fix).

unsafe def main (args : List String) : IO UInt32 := do
  let outDir :: mods@(_ :: _) := args | return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map ({ module := ·.toName })) {}
    (loadExts := true) (level := .private)  -- .exported: value edges collapse 1.47M → 114k on core
  let ctx : Core.Context := { fileName := "<atlas-extract>", fileMap := default, maxHeartbeats := 0 }
  discard <| ((AtlasExtract.run outDir).run' {}).toIO ctx { env }
  return 0
```

**v1 additions:**

1. **Argument position per edge.** Ported from the second prototype, [prototype/reference/ArgPositions.lean](prototype/reference/ArgPositions.lean).
   - For each application `f a₁…aₙ` with `f = .const c`, read `binderInfos` of `c`'s type, and visit each `aᵢ` at the strongest of {explicit, implicit, inst-implicit}.
   - Memoise on (Expr, position), with the memo reset per constant. Without memoisation, the interpreted run stalled.
   - This walk was about 3× slower than the base extractor on core. Add a subterm-count cap per declaration that falls back to plain `getUsedConstants` with pos=3, and log the 20 slowest and largest declarations (review fix).
2. **Integer ids, `edges.tsv`, `members.tsv`**, buffered writes, `unit.json`.
3. **Flags:** `prop_instance`, `uses_sorry` (the value mentions `sorryAx`), layer, and a module `doc_title` (see above).
4. **Sanity check.** If an implausible number of Mathlib theorems load without values, the private oleans are missing: **exit 3**, which hard-fails the run.
5. **Memory guards.** Log `transMemo` size, the likely hotspot at Mathlib scale. `ATLAS_EDGES=type` is an emergency mode that emits statement edges only.
6. **Fallback run mode.** `lake env lean --run Main.lean`, which gave identical output at about 2x the time.

**Statement vs proof edges.** Both are kept, but "value" is only a proof for theorems (review fix):
- *type* edges, from `ci.type`, give "the statement is about X".
- *value* edges of **theorems and Prop-instances** give "the proof uses Y".
- *value* edges of **definitions, structures, classes and inductives** are definitional, not proofs. Example from core: `Monad → Applicative` comes out as a value edge. The pipeline turns them into DEFINES and STRUCT (§6.1).
- On core, value edges outnumber type edges by a wide margin for these kinds, e.g. structure 14,523 vs 427 [verified]. Mislabelling them "proof uses" would hide the class hierarchy, the backbone of the map.
- On core, statement edges from theorems go 74% to types and definitions, and proof-only edges go 44% to theorems [verified].

**Filtering and collapsing.** Auxiliary constants are folded at extraction. Helpers without a parent are made transparent: their dependencies pass through rather than being dropped. On core, 34,568 constants are transparent, and all were checked to be auto-generated. **Nothing semantic is dropped at extraction.** Hubs, instances and tactic internals are handled in the pipeline (§6). `members.tsv` records the rule that fired for every folded constant, so merge errors can be debugged and search can resolve `Foo.mk → Foo`.

**Validated locally on Lean 4.36.0** (Apple M5, 16 GB) [verified]:
- The prototype builds (`lake build`, about 10–15 s).
- `Init Std Lean` gives 2,419 modules and 212,738 constants, which become 90,825 nodes and 2,093,457 edges (0.65M type, 1.44M value).
- Runtime is 13–19 s, with max RSS 1.2–1.5 GB. Two runs give byte-identical output.
- Re-run from `prototype/extractor/` in the project folder while finalising this plan: same counts, 17.6 s, 1.37 GB max RSS.
- At the `.exported` level, value edges collapse to 114k. `.private` is mandatory.
- Interpreted `lean --run` gives identical output in 37 s.
- A third-party toy package run through `lake env` merges ctor, projection, rec, `match_`/`proof_`/`eq_`/`induct`, `_sizeOf` and deriving helpers correctly, and resolves private-lemma edges and the simp, deprecated and private flags.
- Argument positions were extracted on Init+Std (212,552 constants in 34.5 s): 69.4% explicit, 15.1% implicit, 15.5% inst-implicit.
- **New today:** Mathlib master's `Cache/IO.lean` lists `.olean.private` (marked optional) among the files packed into each cache archive ([source](https://github.com/leanprover-community/mathlib4/blob/master/Cache/IO.lean)). The cache therefore currently ships private oleans, which means proof edges are available, but this must still be confirmed in a real CI run.

**Still to validate against Mathlib (M0/M1):**
- Runtime, peak RSS and disk on the runner. Projected 1–3 min of extraction plus a 10–100 s import, 6–8 GB RSS (about 4.9 GB of it clean mapped olean data), and about 7.5 GB of cache plus about 3 GB of toolchain on a 14 GB SSD. One researcher speculated "tens of GB"; Mathlib's own leanchecker job, which loads every proof, runs 24 min on `ubuntu-latest`, so that seems unlikely.
- That the compiled exe runs Mathlib's environment-extension initializers. Otherwise use the `lean --run` fallback.
- Node and edge counts: projected 400–500k and 8–12M, with 30M as the budget. Reconcile with `api.jsonl` (278,190 thm + 77,339 def on 2026-12-10) by **exact name set**, not a ratio (review fix). From `members.tsv`, take the non-private, non-unsafe, non-`isInternalDetail` constants under the Mathlib roots. That is exactly how Mathlib's `dumpReasonableDecls.lean` defines `api.jsonl`. Then diff the two sets and log the differences.
- Merge behaviour on `to_additive`/`to_dual`, `simps`, `irreducible_def`, `alias`.
- That `.olean.private` files actually land after `lake exe cache get`.
- Archive and Counterexamples (review fix). `lake exe cache get` with no arguments fetches only the `Mathlib.lean` closure. `Archive` and `Counterexamples` are allowed cache roots, and `docs/100.yaml` has 11 `Theorems100.*` landmarks. So CI runs `lake exe cache get Mathlib Archive Counterexamples` and `atlas-extract raw Mathlib Archive Counterexamples`. Archive gets its own visible "Showcase" layer and is excluded from the Mathlib count gates. M0 confirms that its private oleans arrive.
- The current accessor for the translations map in `Mathlib/Tactic/Translate/Core.lean`. The directory exists today with `ToAdditive.lean` and `ToDual.lean` [verified]; the accessor is [verify].

## 6. Graph processing

All of this happens in `pipeline/` (Python 3.13 via `uv`: polars 2.2.0, pyarrow 26.0.1, **`igraph` 1.0.0** (PyPI's `python-igraph` is now a legacy stub), scipy, numpy [verified on PyPI]). No conda is needed for the MVP.

**1. Edge classes.** Every edge is stored. Each gets a class from the source kind *and* the side, decided by versioned rules in `classify.py` + `plumbing.yaml` (review fix):
```
INFRA    if dst ∈ hubs or dst.layer == machinery or dst ∈ plumbing.yaml
         or (pos == inst-implicit and not dst.prop_instance) or (dst is a non-Prop instance)
         or (src is def/abbrev and dst ∈ {PProd, PUnit, *.brecOn, *.below})   # structural-recursion artifacts
STRUCT   elif src is structure/class and dst is a parent (getStructureParentInfo)
ABOUT    elif side ∈ {type, both}
DEFINES  elif src ∈ {def, abbrev, structure, class, inductive, data instance}   # body/field deps
USES     elif src ∈ {theorem, prop_instance}                                    # genuine proof deps
MIRROR   (to_additive / to_dual pairs) comes in R1.
```
In the UI, ABOUT and DEFINES form the "statement / definition" lens, and USES is the "proof" lens.
Measured on core, cumulative share of raw edges kept: folding leaves 75.8%; dropping inst-implicit edges leaves 63.9%; dropping instance, projection, ctor and rec targets leaves 48.1%.

**2. Hubs.** The top 0.1% of targets by in-degree, with hysteresis (enter at the top 0.1%, leave above 0.2%). On core, 0.1% of nodes receive **54% of edges**: Eq, Nat, OfNat, … [verified]. Hubs are kept as nodes and shown as "capitals". Their edges are excluded from browser adjacency and shown as counts ("+812 edges to foundational hubs"). Undirected shortest paths through hubs average 2.62 hops and mean nothing.

**3. IDF weights and backbone.** `w = ln(N / (1 + indeg_cls(dst))) × pos(1.0 / 0.6 / 0.2) × side(type 1.0, value 0.8)`. `backbone_rank` is the edge's rank among its source's edges of the same class. On core, a top-2 backbone keeps 14.8% of filtered edges, keeps 100% connectivity, and cuts the largest hub's in-degree from about 60k to 1,213 [verified]. Mid-zoom viewport edges use only backbone ranks ≤ 2.

**4. Transitive reduction.**
- **MVP:** in the browser worker, only for cone "skeletons" (≤ 10k nodes): bitset DP in topological order, then a layered layout.
- **Later:** an offline `redundant` flag, computed with a compiled implementation (import-graph's `transitiveReduction` in Lean, or Rust). Python bitsets do not scale past about 80k nodes. On core's statement graph, exact reduction removed 56% of edges.

**5. Hierarchy and clustering.**
- **Geography is the folder tree:** package → area (second module component, e.g. `Mathlib.Algebra`) → subarea → module. It is stable and recognisable.
- `areas.yaml` holds display names, colours and remaps. In R1 it gains a curated about-14-continent mapping that splits grab-bag folders (`Data/`, `Order/`, `Logic/`).
- **Leiden** dependency communities (leidenalg 0.12) are a later recolouring *lens*, never geography. Folder structure and dependency communities agree poorly (NMI 0.34), and Leiden reshuffles between runs.
- Infomap degenerated into one giant top-level module on this graph, so it is not used.

**6. Importance (two scores, never raw PageRank for theorems).** In MathlibGraph, the 100-theorems list sits at a median 52nd PageRank percentile and 28% of those theorems have in-degree 0 [verified].
- **Concept score:** PageRank on the reversed ABOUT ∪ DEFINES ∪ STRUCT graph over definitions, structures, classes and inductives. Using ABOUT alone would leave almost no concept-to-concept edges (review fix). In MathlibGraph's all-edge PageRank, overview.yaml concepts sit at a median top 4.6%. That validation does **not** carry over to this formulation, so re-measure recall against overview.yaml on the M1 output before using the score for labels.
- **Summit score:**
  - 3 × [appears in 100, 1000, overview or undergrad yaml, or carries a Wikidata/Stacks tag];
  - plus 0.5 × has_doc (only 2.8% of theorems have one);
  - plus log(ancestors)/c, with ancestors estimated by HyperLogLog propagated in topological order (R1);
  - minus penalties for simp, ext, norm_cast and `_iff/_def/_apply/_eq` patterns.
- `importance u8` is the larger of the two normalised scores.
- `min_zoom` gives each module about √n labels, ordered by importance.

**7. Layout: two levels, stable by construction.**
- **Areas:** Fruchterman–Reingold (FR) on the ~35-node area graph sets the area centres.
- **Modules:** igraph FR (`grid="grid"`) on the module graph.
  - Link weight = Σ w over non-INFRA declaration edges + 0.5 per direct import, keeping the top 12 per module, symmetrised.
  - One virtual hub per area, at weight ≈ 0.3 × median, keeps areas together.
  - Measured on a synthetic graph of 10.5k modules and 60k edges: **FR 1.4 s, DrL 22.8 s** [verified].
  - Then scale so the disks cover about 30% of the hull, and remove overlaps with `scipy.spatial.cKDTree` pair pushes.
- **Declarations (MVP):** sunflower slots inside each module disk: `r = s·√(k+0.5)`, `θ = k·137.508°`. Slots are first assigned in source order, so the basic definitions at the top of a file sit in the centre. The client computes coordinates, and nothing is shipped.
  - Each disk is sized for about **1.5× its current count** (review fix). Mathlib grows by about 180 declarations a day net, and pinned centres plus √n growth would otherwise overlap neighbours.
  - When an area's overlap passes a threshold, run a bounded local push or trigger an edition.
- **Daily updates move nothing that persists** (review fix: the gate is scoped). Mathlib moves declarations between files every week; 133 files are `deprecated_module` stubs today. A global "max displacement = 0" gate would therefore fail almost every day. Instead:
  - **Gate:** displacement = 0 for every node whose uid **and** module are unchanged, and for every persisting module.
  - A **cross-module move** is recorded as `moved` in `diff.parquet` and animated in the viewer. Only the count is gated (e.g. ≤ 0.5% of nodes a day, overridable).
  - **Module lineage** is part of M2, not R1. A renamed or split module inherits its centre from its `deprecated_module` stub, or from Jaccard overlap of member uids.
  - A new declaration takes the next free slot at the rim.
  - A new module goes to the weighted centroid of its placed neighbours, or its area centroid, then moves along a spiral to the nearest free spot.
  - A renamed declaration inherits its slot through the folded `alias` member (§4). The old name never claims a second slot.
  - A deleted declaration leaves a hole until the next edition.
  - The reason for pinning: a seeded but unpinned relayout moved existing nodes a median **8.3%** of the map span [verified].
- **Editions:** manual in the MVP, then on each `v4.X.0` tag. Full FR seeded from the previous positions, Procrustes-aligned, slots compacted, a drift report (median ≤ 3% of span), and an animated morph in the viewer.
- **R1 "real geography":** per-module local force layout. Each module's external neighbours become pinned anchors on the disk boundary, so a lemma that uses Topology sits on the side facing Topology. Existing nodes are pinned with igraph per-vertex bounds, verified to pin exactly. [graph-tool 4.3 `sfdp_layout(multilevel=False, pos=…, pin=…)`](https://graph-tool.skewed.de/static/docs/stable/autosummary/graph_tool.draw.sfdp_layout.html) is the alternative, but it is conda-only and ignores `pin` unless `multilevel=False`. Also in R1: GMap-style region polygons (`shapely.voronoi_polygons`) and x,y coordinates shipped as uint16.

## 7. Frontend

**Stack** (npm-verified today):
- Vite **8.4.2**, TypeScript **7.0.x** (fall back to 6.x if tooling lags), **React 19.3** for the shell only.
- **deck.gl 9.4.2** (`@deck.gl/core`, `/layers`, `/extensions`), pinned to `~9.4`, WebGL2, `OrthographicView`.
- **@uwdata/flechette 2.8.1** for Arrow.
- comlink 4.4 (optional) and flatbush 4.9 in workers.
- Node 24 LTS in CI. Node is not installed locally; install it with a project-local version manager or build only in CI until M4.
- **Only built-in deck.gl layers**, because deck.gl 10 is in alpha and custom shaders would break on upgrade. WebGPU stays off; deck.gl itself says it is not production-ready in 9.4.

**Level of detail:**

| Zoom | Layers |
|---|---|
| World | Area regions (module-disk unions in the MVP, polygons in R1) with area labels; top-K module links (`LineLayer`, opacity by weight) |
| Area | Module disks (`ScatterplotLayer`) labelled with the file's doc title (e.g. "Sylow theorems"), using `CollisionFilterExtension` with priority = module size; landmark icons |
| City | All declarations in **one** binary-attribute `ScatterplotLayer`, revealed through `DataFilterExtension` on `[min_zoom, first_seen_day]` plus kind/layer/area filters. About 30 areas are grouped into about **8 hue families** with lightness variants, since hue alone stops being distinguishable after about 10–12 colours. Stroke = kind |
| Street | Declaration labels; backbone edges inside the viewport from the worker, capped at 3k |
| Any | Selection edges (ABOUT solid, USES faint, separate colours for dependencies and dependents), cone lighting via a u8 per-node attribute buffer, route arcs |

**Core interactions:**
1. **Orient:** pan and zoom; hover an area to see its aggregated inflows.
2. **Find:** a worker does binary-search prefix lookup on sorted names plus a last-component index; FlexSearch fuzzy search comes in R1. Loogle, LeanSearch and LeanExplore are linked for type and semantic queries.
3. **Inspect:** a card with kind, flags, module title, first seen, counts, and links:
   - `https://leanprover-community.github.io/mathlib4_docs/<Mod/Path>.html#<name>`
   - `https://github.com/leanprover-community/mathlib4/blob/<sha>/<path>.lean#L<a>-L<b>`
   - leanviz and Loogle.
   It lists dependencies and dependents with *statement / proof / plumbing* toggles.
4. **Trace:** foundations and consequences cones by capped BFS (whole-graph BFS on 800k nodes / 11.2M edges took 74–82 ms [verified]), with per-area counts and the reduced skeleton.
5. **Connect:** directed route A→B over the IDF-weighted graph (using the shipped `Uint8` weights) with hubs and INFRA removed. It uses **bidirectional Dijkstra with a node budget**, because an unbounded search on about 450k nodes is slow when no path exists. When there is no directed path, show the most specific shared foundations (minimal common ancestors over BFS cones). Benchmark on the M1 output before fixing the p95 target (review fix).
6. **Watch:** a "new in 7/30 days" glow; the time slider comes in R2. Declarations from before the first snapshot have `first_seen = null` and show as "before <baseline date>", never as new.
7. **Share:** `#/d/<LeanName>`, `/foundations`, `/route/<a>..<b>`, `?at=<snapshot>&cam=<anchor>+dx,dy,z` (review fix).
   - The camera is stored relative to a named anchor (a module or declaration), so links survive editions.
   - `?at=` resolves to the nearest of the last 30 hosted snapshots, with a banner, until R2.
   - URLs always carry names, resolved through uid and lineage.

**Accessibility** (part of M4 acceptance, not deferred; review fix):
- Keyboard pan, zoom and selection.
- An accessible DOM side panel that mirrors the canvas: search results, card, dependency lists, and cone and route results as lists.
- Area names always shown as text labels, not colour only.
- `prefers-reduced-motion` turns off edition morphs and the "new" glow animation.
- WCAG AA contrast for all text.

**Performance and payload budgets** (CI-enforced):
- Initial JS ≤ 450 KB gz.
- First map ≤ 1.2 MB of data and ≤ 2.5 s on 50 Mbit/s; all dots ≤ 6 s; names ≤ 3 MB; adjacency ≤ 6 MB, loaded lazily on first click.
- 50–60 fps with all dots on a 2020+ laptop (deck.gl's guide: about 1M scatter points at 60 fps).
- JS heap ≤ 400 MB.
- Worker queries (search, neighbours, cones) < 150 ms p95. The route target is set after the M1 benchmark.
- A modules-only reduced mode on narrow or low-memory devices.

## 8. Continuous updates

**Triggers** (`snapshot.yml`):
- cron `17 12 * * *`, which is 2 h 17 min after Mathlib's 10:00 UTC tag. The off-the-hour minute avoids dropped scheduled runs.
- A retry cron at `17 18 * * *`.
- `workflow_dispatch(ref, relayout, force, accept_count_change)` for same-day re-runs and editions.
- `concurrency: snapshot` so runs never overlap.
- **State and idempotency** (review fix). GitHub marks every newly published release as "latest" by default, so "fetch state from the latest Release" would let any re-run or backfill for an old ref overwrite the daily ledger. Instead:
  - `snapshots/index.json` is the **only** pointer to the last good snapshot. State is loaded by explicit `snapshot_id`.
  - The idempotency marker is the index.json entry for the tag, not the Release. `force: true` overrides it.
  - Releases are created with `make_latest: false`. Nothing reads "latest".
- **Backfills** run in a separate `backfill.yml`. It has its own isolated ledger and writes only prereleases, which never feed the daily ledger.

**Job DAG:**
1. **resolve** (1 min): take the newest `master-*` tag (`git ls-remote --tags --refs … 'master-*' | awk '{print $2}' | sort | tail -1`), not `master-$(date)`, which does not exist before 10:00 UTC. Skip if index.json already has it, unless `force`.
2. **extract** (`permissions: contents: read`, **no secrets**, 90-min timeout):
   - free disk (`rm -rf /usr/local/lib/android /usr/share/dotnet /opt/ghc`, as leanviz does);
   - install elan, or use `leanprover/lean-action` with `use-mathlib-cache: true` (pin by SHA, [verify] the current tag);
   - shallow clone at the tag, `lake exe cache get Mathlib Archive Counterexamples`, then `lake build --no-build Mathlib Archive Counterexamples` (the cache-completeness gate);
   - copy `lean-toolchain` into `extractor/` and run `lake build`;
   - `set -o pipefail; lake env atlas-extract raw Mathlib Archive Counterexamples` under `/usr/bin/time -v`;
   - zstd the output and upload it as an artifact (14 days). Logs and `time.txt` are uploaded with `if: always()`, so they survive failures.
3. **build** (no Lean, no secrets): load `state.parquet` of the `snapshot_id` that `snapshots/index.json` names, run `uv run atlas build`, run `vite build`, and run the **gates**.
4. **publish** (`contents: write`, `pages: write`, `id-token: write`), in this order (review fix):
   1. Create a **draft** Release `snap-DATE` (`make_latest: false`) with the Parquet files, `state.parquet`, `web.tar.zst`, `unit.json`, `DATACARD.md` and `NOTICE`.
   2. Deploy Pages: the app, today's bundle, and the previous 29 bundles re-unpacked from their Releases.
   3. Mark the Release published.
   4. Append the entry to `snapshots/index.json` and commit it.
   5. Ping the dead-man switch.

   If step 2 fails, nothing points at the draft. The 18:17 retry, or a `force` dispatch, redoes the run cleanly.

**Gates** (all must pass, otherwise nothing deploys and the site stays on the last good snapshot):
- schema and enums valid; referential integrity holds; **no duplicate uid; no two live nodes share a slot**;
- **exact name-set equality** with `api.jsonl` for the same sha, with the differences logged (review fix);
- Mathlib node count within ±2% and edges within ±5% of the previous snapshot. A deliberate shift, such as a toolchain change that renames auto-generated declarations, is accepted with `accept_count_change=true`, recorded in index.json. Without that, one legitimate change would freeze the site indefinitely;
- about 30 spot checks, e.g. `Nat.Prime.two_le` has an ABOUT edge to `Nat.Prime`, `Monad` has a STRUCT edge to `Applicative`, and `instProperSpaceReal` exists and is flagged `prop_instance` (confirm the auto-generated name on the M1 output);
- ≥ 98% of yaml landmarks resolve, Archive included;
- **scoped drift = 0** (persisting uid + module); cross-module moves ≤ 0.5% of nodes;
- bundle budgets met;
- the sanity check passed.

**Other workflows:**
- `canary.yml`, weekly Monday 06:17: builds and runs the extractor against the newest `bump/v4.X.0` commit in mathlib4-nightly-testing that has a cache, to catch Lean API breaks before master bumps. (The legacy nightly-testing pipeline was retired on 2026-11-13.)
- `history.yml`, daily, **from M0** (review fix). It downloads Mathlib's `import-graph` artifact (`api.jsonl`, about 3.2 MB zipped) for each `master-*` tag commit and stores it in a Release or an HF dataset, about 1 GB a year. These artifacts expire after 90 days, so every day of waiting loses free history for good. It also seeds `first_seen` for the last 90 days.
- `prune.yml`: retention.
- No heartbeat workflow (review fix). An artificial commit either counts as activity, in which case the real daily `index.json` commit already does, or it does not, in which case it is useless; keepalive tricks are also a policy risk. The healthchecks.io dead-man switch catches a disabled cron. The runbook says to re-enable with `gh workflow enable snapshot.yml`.
- `ci.yml`: golden toy test, core counts keyed by toolchain (`core-counts.<toolchain>.json`, regenerated by the canary), determinism, pipeline unit tests on the core fixture, Playwright screenshots over 12 fixed cameras.

**Runner requirements:** a public repo on `ubuntu-latest` (4 vCPU, 16 GB RAM, 14 GB SSD). Expected about 30–40 min per day. Contingencies if M0 fails (review fix):
- An 8-core / 32 GB larger runner at $0.022/min, about $20–25/month in minutes, **plus a GitHub Team seat (about $4/user/month)**. Larger runners need an organisation on Team or Enterprise.
- A self-hosted runner: your 16 GB Mac, or a Hetzner box at about €41–138/month. A self-hosted runner must never be attached to a public repo's PR workflows.

**Storage and publishing:**
- **MVP:** GitHub Pages (1 GB site, 100 GB/month soft bandwidth, [limits](https://docs.github.com/en/pages/getting-started-with-github-pages/github-pages-limits)) serves the app, the current and previous bundles, and `latest.json`. GitHub Releases are the immutable archive: Parquet, state, `web.tar.zst` for one-dispatch rollback. Release assets cannot be fetched from browsers (no CORS), so the web bundle always goes on Pages.
- GitHub does not report Pages bandwidth, so measure traffic with a cookieless counter or by putting Cloudflare in front early (review fix).
- **R2 milestone,** or earlier if traffic passes about 50 GB/month: move data to a Cloudflare R2 public bucket behind a custom domain (zero egress; $0.015/GB-month, rising to $0.0185 in 2027 [verified](https://developers.cloudflare.com/r2/pricing/)) and the app to Cloudflare Pages. Mirror Parquet to a Hugging Face dataset with one git tag per snapshot (CDC Parquet deduplicates well, [HF blog](https://huggingface.co/blog/parquet-cdc)). A `DATA_BASE_URL` build variable makes the move a config change.

**Snapshot versioning and diffs.**
- `snapshot_id = YYYY-MM-DD.sha7`.
- Contracts are semver'd (`atlas-raw/1`, `atlas/1`, `atlas-web/1`); enums and flag bits are append-only.
- Each day writes `diff.parquet` (added / removed / renamed via alias / moved module / deprecated) plus `summary.json` per area, which drives "new this week" and an RSS feed (M5).
- `stmt_changed` and `proof_changed` need a version-stable structural `type_hash`, our own FNV over the Expr DAG because Lean's `Expr.hash` is not stable across versions. That arrives in R2.
- Retention: daily snapshots 90 days; Monday and `v4.X.0` snapshots forever.

**Failure isolation:**
- The extract job, which runs Mathlib code, holds no credentials. The build job treats the artifact as data: size caps and schema validation.
- A toolchain bump that breaks the extractor costs at most a day: the site stays on the last good snapshot, one labelled tracking issue is opened or updated (`if: failure()`), the fix goes forward, and the run is re-dispatched.
- A cache miss is retried at 18:17. The next day's tag is the natural recovery, and any gap is marked in `index.json`.

**Monitoring:** the tracking issue, GitHub failure emails, a healthchecks.io dead-man switch (free; needs an account, see §13), `status.json` shown as a footer ("Mathlib master-2026-12-10 · 4ff8295 · updated 3 h ago"), and run metrics (duration, RSS, counts) appended to `index.json`.

**Cost:**
- MVP: **$0/month.** Optional domain about $1.
- Full vision: about $0–5/month for infrastructure (R2 storage of 10–40 GB, HF free).
- Contingency runner: about $20–25/month.
- The optional LLM layer is costed in §10.

## 9. Ecosystem expansion beyond Mathlib (R3)

**Enumeration.** `leanprover/reservoir-index`: 979 packages, a 6 MB tarball with `metadata.json`, `versions.json` and `builds.json` per package. Of those, 643 depend on Mathlib, but only 64 pin the current toolchain, and in forced current-stable builds only 59 of 283 succeeded [likely]. "Only projects compatible with current Mathlib" would therefore drop about 90%, including FLT, Formal Conjectures and Equational Theories.

**Version-skew strategy (adopted from pipeline_first):**
1. **Each project is its own immutable unit,** keyed by (package, rev, toolchain, extractor_version), extracted in its own Lake environment at its own pin. Run `lake exe cache get` for Mathlib, `lake build` the project, then `atlas-extract --own-packages <pkg>`, which emits only the project's own declarations plus the external names they reference. Units are kept forever. Unchanged projects are carried forward by reference.
2. **Reconcile onto the newest canonical Mathlib snapshot,** in this order:
   1. exact name;
   2. the `@[deprecated] newName` chain;
   3. our **rename ledger**, accumulated from every daily snapshot (it outlives Mathlib's 6-month alias deletion);
   4. otherwise a **ghost node** `mathlib@<rev>:<name>`, which keeps its old position if the ledger knows it.
   A per-project drift metric (% direct / alias / ledger / ghost) is published.
3. **Extractor compat:** older toolchains get a `compat/v4.N` branch of the extractor, frozen whenever the Lean API changes.
4. **Tiers:**
   - **Tier 1, daily if HEAD changed:** FLT, PFR, PrimeNumberTheoremAnd, Carleson, formal-conjectures, CSLib, Physlib, InfinityCosmos, SphereEversion, CamCombi, teorth/Analysis, Equational Theories.
   - **Tier 2, weekly:** Reservoir Mathlib dependents whose last Reservoir build succeeded.
   - **Tier 3, monthly:** quarantined after 3 failures.
   - Each project is one matrix job with `fail-fast: false`, no secrets and a timeout.
5. **Discovery** (`discover.yml`, cron `17 */3 * * *`): `git ls-remote` for tags, the reservoir-index HEAD, and one batched GraphQL query for project HEADs. It dispatches only missing unit keys. GitHub webhooks only work on repos we own, so we poll.
6. **On the map:** each project is an **island** placed next to the area its edges point at most (FLT next to Number Theory), with **bridges** aggregating its edges into Mathlib. Trust markers show `sorryAx` and custom-axiom reachability and open versus solved for formal-conjectures.
7. **Later:** DeepMind Formal Papers / PaperLib (about 28k AI-generated packages using `@[megatheorem]` axioms) comes as a separately marked archipelago, PaperLib first. Docstring and statement text are redistributed only where the project's licence allows; names and edges are always published.

## 10. Semantic layer (phased)

- **S0, free, in the MVP:**
  - Module titles from Mathlib's required `/-! # Title -/` headers.
  - Docstrings, using `has_doc` as a landmark signal.
  - Curated yaml for landmarks and area anchors.
  - Wikidata, Stacks and Kerodon links from the `crossrefs.json` in Mathlib's import-graph artifact (Apache-2.0 provenance), not the unlicensed crossref-exports repo.
  - Wikipedia links via the 1,176 enwiki articles behind 1000.yaml Q-ids.
  - Do **not** use MSC2020 as the taxonomy (CC BY-NC-SA), and do not rely on Wikidata P14534, which only 115 items use [verified].
- **S1, with R1:**
  - Landmark tiers T1 ≈ 40 (world), T2 ≈ 400 (area), T3 ≈ 4k (subarea).
  - Leiden communities as a lens: warm-started with `initial_membership`, group ids matched across days by Jaccard overlap.
  - Evaluate backbone recall against human blueprint graphs (FLT, PFR, Carleson, PNT+).
- **S2, informal one-liners (R4):** the LeanExplore design.
  - Per-declaration context: the statement source slice, docstring, module title, and signatures plus existing one-liners of its top ABOUT targets.
  - About 8 declarations per request, grouped by module and sent in dependency order.
  - The **fingerprint** covers the statement, the hashes of definitions it quotes, the prompt version and the model, so proof-only edits never trigger a rewrite.
  - Requests go through the Message Batches API with structured outputs (`output_config.format`): `{title|null, one_liner ≤160 chars, stmt_kind, salience 0–3, area_tags}`. Forced `tool_choice` returns a 400 on Opus 5.5 and Sonnet 5.5.
  - Today's run submits; the next run collects, so annotations lag by ≤ 24 h.
  - **Model:** default `claude-opus-5-5` at low effort (its thinking cannot be disabled), decided by a blind 500-declaration eval against `claude-sonnet-5-5` and `claude-haiku-5-5`. Batch prices per MTok (input/output) are $2/$10, $1/$5 and $0.05/$0.25 respectively (50% of list).
  - **One-off cost for about 400k declarations:** about $800–2,600 (Opus 5.5), $400–900 (Sonnet 5.5) or $20–46 (Haiku 5.5). Daily updates afterwards: about $1–6, $0.5–3 or under $0.15.
  - Cards carry an "AI-generated" badge, always show the statement, and have a report link.
  - Bootstrap and evaluate against LeanSearch v2 (Apache-2.0, v4.28); do not redistribute LeanExplore's database, whose licence is unstated.
- **S3, embeddings and search (R4+):**
  - Voyage embeddings of the summaries (`voyage-4-lite` or `voyage-4`; 80M tokens fit within the free 200M) or the open-weight `voyage-4-nano`.
  - "Related" edges and an optional UMAP semantic layout (umap-learn 0.6), placing new points each day with `transform` and morphing between the dependency map and the semantic map.
  - LLM-named area and community labels.

## 11. Milestones

| # | Deliverables | Acceptance | Effort |
|---|---|---|---|
| **M0 Spike** (week 1) | Public repo under a free org, Apache-2.0. `prototype/extractor/` promoted to `extractor/`. `spike.yml` (§14) runs a **two-cell matrix** on `ubuntu-latest`: `v4.36.0` (the exact validated code and toolchain) and the newest `master-*` tag (forward compatibility; master is on v4.37.0-rc2 today). `history.yml` starts archiving `api.jsonl` (review fix). Zulip question posted on #mathlib4 about long-term `.olean.private` cache policy. Optional: the same extraction on your Mac against Mathlib `v4.36.0` (about 7 GB download), for numbers within an hour. | A green `v4.36.0` cell with recorded job time, peak RSS, free disk at peak, and node/edge counts. Value edges present, including Archive's. Initializers work (or the fallback is chosen). The `master-*` cell is green, or its API break is diagnosed. **Thresholds:** job ≤ 60 min, RSS ≤ 13 GB, free disk ≥ 1 GB, name-set diff against `api.jsonl` explained. Otherwise the fallback is documented (type-only mode, transMemo fix, or larger runner). | 3 dev-days |
| **M1 Extractor v1** (week 2) | Kernel-name ids + display names, int ids, `edges.tsv` with side+pos, `members.tsv` (with `alias` role), module titles with fallback, prop_instance (thmInfo) and uses_sorry flags, STRUCT parents, `unit.json`, sanity exit 3, memory logging, subterm cap, `ATLAS_EDGES` mode. Golden toy test (15+ fold cases), toolchain-keyed core counts, determinism check in `ci.yml`. | Byte-identical output on two runs of the same sha. No duplicate kernel names. Core counts match the toolchain's golden file. Extraction + import ≤ 10 min and **peak RSS ≤ 12 GB** on the runner; the 20 slowest and largest declarations are logged. `raw.tar.zst` ≤ 150 MB. Route and cone benchmark on the output. | 4 dev-days |
| **M2 Pipeline v1** (weeks 2–3) | `atlas build`: ingest, ledger (uid, first_seen, slots, aliases, hubs), **module lineage**, areas, classify (ABOUT/DEFINES/STRUCT/USES/INFRA), IDF and backbone, module links, layout (areas, modules, slots with 1.5× headroom, incremental placement), importance and min_zoom, bundle, gates. Parquet dataset + `DATACARD.md` + `NOTICE`. | On real Mathlib raw: ≤ 10 min and ≤ 6 GB RAM. Bundle budgets met. **Replaying 30 real consecutive daily tags** (they exist since 2026-03-04) gives scoped drift 0, cross-module moves ≤ 0.5% per day, no overlaps, slots inherited through aliases, and renamed modules keeping their centres (review fix). The DuckDB `read_parquet` counts match. Concept-score recall against overview.yaml measured. | 6 dev-days |
| **M3 Daily automation** (week 3) | `snapshot.yml` (resolve, extract, build, publish in draft → Pages → publish → index order), `backfill.yml` (isolated ledger, prereleases), retry cron, `force` and `accept_count_change` inputs, Pages (placeholder page), `index.json`, tracking issue, prune, healthchecks, runbook. | 5 consecutive unattended days. A same-day re-run is a no-op, and `force` redoes it. A backfill run leaves the daily ledger untouched. An injected Pages failure leaves no dangling state, and the retry succeeds. An injected broken toolchain keeps the last good snapshot live and opens an issue, and the next day recovers. Dispatch rollback works. | 3 dev-days |
| **M4 Viewer v1** (weeks 4–5) | Vite/React/deck.gl app: LOD layers, labels, workers (decode, positions, reverse CSR, search, neighbours), card with links, filters (layer, kind, area, new in N days), URL state with anchor-relative cameras, reduced mode, accessible side panel, Playwright screenshots. | Budgets in §7 met in Chrome, Firefox and Safari on an M1 and an Intel Iris Xe laptop. Exact-name search returns top-1 on a 200-name sample. Deep links restore the view. **Accessibility checks in §7 pass** (keyboard-only walkthrough, reduced motion, AA contrast). | 7 dev-days |
| **M5 Connections + launch** (week 6) | Cones with per-area breakdown and skeleton, directed routes (bidirectional Dijkstra with budget) with shared-foundations fallback, lens toggles, About/methodology page (edge semantics, the 74% elaborator caveat), privacy page, "new this week" + RSS, landmark labels v0. Zulip announcement; contact the leanviz, Tau Ceti and Mathlib Initiative maintainers. | Cone p95 < 150 ms; route p95 meets the target set from the M1 benchmark. ≥ 80% of 30 benchmark routes judged sensible by a mathematician. Live and updating daily for ≥ 10 days. No open P0s. | 5 dev-days (MVP total about 28 dev-days, about 6 weeks) |
| **R1 Geography v2 + readable edges** | Curated continents, anchored per-module layout, region polygons, uint16 coordinates, editions with morph. MIRROR edges and to_additive folding, HLL ancestors, Leiden lens, FlexSearch, canary live. | Median edge length within modules down ≥ 30% compared with sunflower slots. Daily scoped drift 0. Edition drift ≤ 3%. ≥ 90% of subareas contiguous. Backbone recall measured against FLT/PFR blueprints. | 3 weeks |
| **R2 Time + storage** | `type_hash`, statement/proof-change diffs, deeper first_seen backfill (the archived `api.jsonl` history since M0; monthly from const-dep v4.29.1–v4.36.0; optionally daily tags since 2026-03, about 50–70 runner-hours after a cache-availability probe, run through `backfill.yml`), time slider, move to R2 + Cloudflare Pages + HF mirror. | The slider replays growth since 2026-03. Renames show as continuity. Infrastructure ≤ $5/month. | 2 weeks |
| **R3 Ecosystem islands** | Units, Tier-1 matrix, reconciliation, ghosts, islands and bridges, trust markers, per-project status page, licence gating. | ≥ 10 Tier-1 projects live, each ≤ 10% ghosts. A broken project never blocks Mathlib. | 4–6 weeks |
| **R4 Semantic layer** | S2/S3 from §10: eval, model decision, backfill, daily annotation, embeddings, semantic layout. | ≥ 90% of a graded sample rated correct and useful. Annotation lag ≤ 24 h. Spend within the approved budget. | 3–4 weeks + LLM budget |
| **R5 Hardening/community** | Contract docs, codegen of TS types from `atlas.schema.yaml`, typed dependencies contributed upstream to lean_scout, cross-links with leanviz, accessibility audit, tours. | One external consumer reads the dataset unaided. At least one upstream PR open or merged. | ongoing |

## 12. Risks and mitigations

| Risk | Mitigation |
|---|---|
| Mathlib-scale RSS, disk or time exceed the free runner (all [projected]) | M0 measures them in week 1. Then: free disk; fix transMemo; `ATLAS_EDGES=type`; `lean --run` fallback; 8-core/32 GB runner (about $20/month); `mathlib-const-dep` as emergency data |
| Cache stops shipping `.olean.private` (proof edges vanish) | Packed today [verified in `Cache/IO.lean`]. The sanity check fails hard. Ask on Zulip. Fall back to statement-only with a banner, or a weekly from-source build on a paid runner |
| Lean API churn on monthly RCs (`Linter.deprecatedAttr`, olean levels, `_Internal` helpers) | Weekly canary against `bump/v4.X.0`; last good snapshot stays live; auto-issue; compat branches |
| Mathlib cache infrastructure churn (three backends in 2026) and late caches | `lake build --no-build` gate, 18:17 retry, next-day recovery; follow whatever `lake exe cache get` does at each tag |
| Edge noise: 74% elaborator-inserted, hubs take 54% | Typed classes, IDF backbone, hub capitals, plumbing toggle, About page; tune against blueprint ground truth |
| Merge heuristics mis-merge or miss generators | `members.tsv` with rule codes, golden tests, spot checks; Mathlib-aware pass in R1 |
| Sunflower slots look artificial | Accepted for the MVP; replaced by the anchored layout in R1 |
| Renames without aliases break continuity | Daily snapshots always see aliases while they exist; the ledger keeps them permanently; module lineage (deprecated_module stubs + Jaccard) from M2 |
| Node identity breaks (private-name collisions, upstreaming between packages) | uid from the full kernel name, package as an attribute, no-duplicate-uid gate (§4) |
| Carried-over state gets corrupted (backfills, partial publishes) | index.json is the only state pointer; isolated backfill ledger; draft → deploy → publish order; `make_latest: false` (§8) |
| Gates freeze the site after a legitimate change | Scoped drift gate, an `accept_count_change` override recorded in index.json, toolchain-keyed goldens |
| GitHub limits: 60-day cron disable, delayed crons, Pages 100 GB/month and fixed `max-age=600`, Actions terms | Dead-man switch + runbook (`gh workflow enable`); off-hour crons; cache-busting `latest.json`; move to R2/Cloudflare when needed; we serve only our own site and data |
| Browser performance on weak GPUs or phones | WebGL2 built-in layers only, reduced modules-only mode, lazy names and adjacency, CI budgets |
| Front-end version churn (deck.gl 10 alpha, luma.gl 10) | Pin `~9.4`, no custom shaders, Renovate gated by screenshot tests |
| Duplication and abandonment (8+ visualizers in 2026) | Clear differentiator (global, stable, daily, typed, open data); coordinate with leanviz, Tau Ceti and the Mathlib Initiative at launch; aim to upstream |
| LLM summaries confidently wrong; cost | Eval gate, statement always shown, AI badge, fingerprint caching, user-approved budget |
| Licensing of downstream text | Names and edges always published; text gated per licence; avoid NC taxonomies |

## 13. Open decisions for you (recommended default in bold)

1. **Repo visibility and owner:** **public, under a free GitHub organisation** (required for free 16 GB runners, and keeps the larger-runner fallback open); private means 8 GB runners and billing.
2. **Hosting:** **GitHub Pages + Releases for the MVP, then Cloudflare R2 + Pages + HF mirror at R2**; or Cloudflare from day 1 (needs an account and API token).
3. **Node set shown by default:** **Mathlib only, with Bedrock dimmed and Machinery hidden**; or everything visible.
4. **Default edge lens:** **ABOUT ∪ USES without INFRA**; or statement-only.
5. **Geography:** **folder tree (curated continents in R1), with Leiden as a lens**; or dependency communities as geography.
6. **Edition cadence:** **on each Mathlib `v4.X.0` tag (about monthly)**; or quarterly.
7. **UI framework:** **React 19**; or vanilla TS / Svelte 5 (the map code is framework-independent either way).
8. **Monitoring account:** **healthchecks.io free tier**; or GitHub issues only.
9. **LLM informal layer:** **defer to R4, then run the 500-declaration eval**. Model default `claude-opus-5-5`; the cheaper options are your call.
10. **Ecosystem Tier 1 list:** **the 12 projects in §9**; add non-Reservoir repos through `registry/tier1.yaml`.
11. **Custom domain:** **optional at the MVP**, needed for R2.
12. **Name:** "math-atlas" (check for clashes before announcing; note that a "LeanAtlas" project already exists).
13. **Run the M0 extraction locally first?** **Optional.** It is a 7 GB Mathlib cache download on your Mac, and gives real numbers within an hour, before any CI exists.

## 14. Start here (day 1)

**Status (2026-12-11).**
- **M0 is done.** The repo is public, `history` archives Mathlib's daily declaration lists, and the spike ran on both cells. The decision is in [docs/adr/0001-mathlib-extraction.md](docs/adr/0001-mathlib-extraction.md): the free runner is enough (≈1 min extraction, 7.6–7.9 GiB peak RSS).
- **M1 (extractor v1) is done.**
  - The extractor writes the full atlas-raw/1 contract ([docs/atlas-raw-1.md](docs/atlas-raw-1.md)).
  - `ci.yml` runs the golden toy test (44 fold cases), two core runs with a byte-identical check, invariants including "edges stay within imports", and the toolchain-keyed golden counts.
  - `spike.yml` runs `raw_report.py --strict` and `bench_graph.py`.
  - **Mathlib run 48763351734, all checks PASS:**

    | | v4.36.0 | master-2026-12-11 (Lean 4.37.0-rc2) |
    |---|---|---|
    | import + extraction | 67 s | 73 s |
    | peak RSS | 8.2 GB | 8.6 GB |
    | `raw.tar.zst` | 50 MB | 51 MB |
    | nodes | 410,849 | 418,294 |
    | edges | 13.28M | 13.55M |
    | capped nodes | 0 | 0 |
    | edges or folds outside imports | 0 | 0 |
    | api.jsonl names missing | 0 | 0 |

    Cone p95 (numpy, runner): ancestors about 5 ms; all-edge descendants of hub sources 80–120 ms; uniform sources about 2 ms. Route p95: about 35 ms.
  - **Fixed: module titles from Verso docs** (b5b436e).
    - Mathlib master turned on `set_option doc.verso true` in about 2,500 files, and Verso module docs live in a separate environment extension. Only 5,791 of 11,408 master modules had a `doc_title`.
    - Spike run 48770274088: now 9,730 titled.
    - Of the 2,556 modules that had lost their title, 2,548 have one again, and 2,542 of them exactly match their v4.36.0 title.
    - The 8 still untitled are now import-only re-export files with no module doc.

```bash
# Reproduce the core measurement locally (no downloads)
cd extractor && lake build
./.lake/build/bin/atlas-extract ../.cache/core Init Std Lean
#   modules=2419 constants=212552 transparent=34568 nodes=90329 edges=2115835 axioms=12
bash test/run_toy.sh ../.cache/toy        # golden toy test, same as CI
```

Still open: post the Zulip question in `docs/zulip-draft-olean-private.md` on #mathlib4.
