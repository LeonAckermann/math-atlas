/-
atlas-extract v1: dump the declaration-level dependency graph of a Lean 4 environment in the
`atlas-raw/1` format (PLAN.md §4, §5; the full contract is docs/atlas-raw-1.md).

Usage:  atlas-extract OUT_DIR MOD1 [MOD2 ...]
  e.g.  atlas-extract out Init Std Lean          (or: lake env atlas-extract out Mathlib Archive)
Fallback run mode (no compiled exe; same output, about 9x slower on Init): lake env lean --run Main.lean OUT_DIR MOD...

Output files in OUT_DIR (ids are dense integers from 0, assigned in module order, then
`constNames` order within each module; every file except unit.json is byte-identical across runs):
  unit.json      run metadata, counts, timings, memory, sanity check (the ONLY non-deterministic
                 file). Deleted before the import starts and written last (via a temporary file and
                 a rename), so its presence means this run completed writing.
  modules.jsonl  {i, name, pkg, n_const, doc_title, imports:[[j, is_exported, is_meta]]}
  nodes.jsonl    {i, name, display_name?, kind, m, range, sel, has_doc, n_members, fl:{...}, dep, parents?}
  edges.tsv      src_i TAB dst_i TAB side TAB pos      (no header; sorted by src_i, then dst_i)
  members.tsv    constant_name TAB rep_i TAB role TAB rule TAB unsafe TAB m   (no header)
  summary.json   small deterministic compatibility copy of the M0 summary (no timings)

Environment variables:
  ATLAS_LEVEL=private|server|exported   olean level to import (default private). `exported` and
                            `server` are diagnostics: proof bodies of module-system files vanish,
                            so the sanity check fails (exit 3) unless ATLAS_EDGES=type
  ATLAS_EDGES=all|type      `type`: statement (type) edges only (default all). Saves time, not
                            memory; the value-less-theorem sanity check does not apply in this mode
  ATLAS_SUBTERM_CAP=N       per-declaration budget of the argument-position walk (default 1000000;
                            0 = no expansion: only declarations whose type and value are bare
                            constants keep real positions; the edge set is unchanged)
  ATLAS_MAX_DEPTH=N         expression depth at which the walk gives up (default 10000; stack guard)
  ATLAS_MAX_AXIOMS=N        sanity threshold for value-less theorems (default 1000)
  ATLAS_PROGRESS_EVERY=N    progress line on stderr every N modules (default 500)
  ATLAS_PACKAGE / ATLAS_REPO / ATLAS_REV / ATLAS_TAG / ATLAS_EXTRACTOR_SHA   copied into unit.json
  ATLAS_MANIFEST=PATH       lake-manifest.json for unit.json deps (default ./lake-manifest.json)

Exit codes:
  0 ok
  1 usage
  2 bad environment variable or unreadable manifest (nothing is touched)
  3 proof bodies are missing: either the sanity check failed (more value-less theorems/axioms
    than ATLAS_MAX_AXIOMS; all outputs and unit.json are still written), or the import failed
    because `.olean.private`/`.olean.server` files are missing (Lean 4.36 reads them for every
    module-system file at every ATLAS_LEVEL, so ATLAS_EDGES=type does not help; nothing is written)
  4 any other runtime failure (unknown module, I/O error): outputs are incomplete, no unit.json

Auto-generated declarations (recursors, casesOn, noConfusion, match_/proof_/eq_ lemmas,
_simp/_auxLemma, macro-scoped names, structure projections, constructors, deriving output sharing
the parent's range) are folded into their human-written parent, or made "transparent" (no node;
their dependencies pass through) if they have no parent. v1 additionally folds `@[deprecated]`
aliases into their target and non-subobject parent projections (`D.toC`) into their structure.
-/
import Lean
open Lean Meta

namespace AtlasExtract

/-! ## Folding rules (unchanged from the M0 prototype unless marked v1) -/

/-- `s` starts with `pre` followed only by digits and `_` (as in `Name.isInternalDetail`). -/
def matchPrefix (s pre : String) : Bool :=
  s.startsWith pre && (s.toList.drop pre.length).all fun c => c.isDigit || c == '_'

/-- Companions Lean generates for every inductive `p` (as `p.s`) ... -/
def inductCompanionNames : List String :=
  ["ndrec", "ndrecOn", "noConfusionType", "ofNat", "toCtorIdx", "ctorIdx", "ctorElim",
   "ctorElimType", "below", "ibelow", "brecOn", "binductionOn", "sizeOf_spec"]

/-- ... and for every constructor `p` (as `p.s`). -/
def ctorCompanionNames : List String := ["injEq", "inj", "sizeOf_spec", "elim", "noConfusion"]

/-- Companions recognised from the environment itself (not by name). -/
def isGeneratedCompanion (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  match ci with
  | .recInfo _ | .ctorInfo _ => true
  | _ => isAuxRecursor env n || isNoConfusion env n || isMatcherCore env n

/-- Companion by name: `p.s` where `p` is an inductive (or a constructor) and `s` is a name Lean
generates for it. Returns `p` and the rule code. v1: `rec_N`/`below_N`/`brecOn_N` need the
generated numeric suffix (`T.rec_eq` is a human-written theorem), and `fold` additionally checks
that the constant has no declaration range of its own (`Fin.ofNat` is human-written). -/
def companionByName? (env : Environment) (n : Name) : Option (Name × String) :=
  match n with
  | .str p s =>
    match env.find? p with
    | some (.inductInfo _) =>
      if inductCompanionNames.contains s then some (p, "companion:" ++ s)
      else match ["brecOn_", "below_", "rec_"].find? (matchPrefix s ·) with
        | some pre => some (p, "companion:" ++ pre)
        | none => if s.startsWith "_sizeOf" then some (p, "companion:_sizeOf") else none
    | some (.ctorInfo _) =>
      if ctorCompanionNames.contains s then some (p, "companion:" ++ s) else none
    | _ => none
  | _ => none

/-- Auto-generated *detail* of some other declaration (to be merged into a prefix of its name). -/
def isAuxName (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  n.hasMacroScopes || u.isInternalDetail || isReservedName env n ||
  match u with
  | .str _ s => s.startsWith "proof_" || s.startsWith "match_" || s.startsWith "unsafe_"
               || s.startsWith "grind_" || s == "_unary" || s == "_binary"
  | _ => false

/-- v1: auxiliary constants that Lean caches by type and reuses across the declarations of a module
(abstracted proofs `_proof_N`, simp-preprocessed lemmas `_simp_N`, `_cbv_eval_N`). They are named
after the declaration that created them first, so a use from another node is not a dependency on
that declaration: it passes through to their own dependencies instead. Exception: a `X._simp_N`
(or `_cbv_eval_N`) whose value uses `X` was derived from `X` itself (`@[simp] theorem X`), so a
use of it is a use of `X`. -/
def isSharedAux (env : Environment) (u : Name) : Bool :=
  match privateToUserName u with
  | .str _ s =>
    if matchPrefix s "_simp_" || matchPrefix s "_cbv_eval_" then
      !(env.find? u).any fun ci =>
        (ci.value? (allowOpaque := true)).any (·.getUsedConstants.contains u.getPrefix)
    else matchPrefix s "_proof_" || matchPrefix s "proof_" || go u.getPrefix
  | _ => go u
where
  go : Name → Bool
    | .str p s => matchPrefix s "_proof_" || matchPrefix s "proof_" || matchPrefix s "_simp_"
                  || matchPrefix s "_cbv_eval_" || go p
    | .num p _ => go p
    | .anonymous => false

/-- v1: matchers (compiled `match` expressions, cached and reused across declarations like the
shared auxiliaries) and their equations and splitters (`f.match_1.eq_1`, `f.match_1.splitter`). A
node's own matcher contributes nothing (its body is companion noise: `casesOn`, `Unit` thunks), so
neither does another node's: a use maps to no node. -/
def isMatcherLike (env : Environment) (u : Name) : Bool :=
  isMatcherCore env u || go (privateToUserName u)
where
  go : Name → Bool
    | .str p s => matchPrefix s "match_" || go p
    | .num p _ => go p
    | .anonymous => false

/-- v1: notation and autoParam helpers (`_aux_<Module>___macroRules_…`, `…___unexpand_…`,
`x._autoParam`, `_auto_N`): their values are `Syntax` trees, not dependencies of the declaration
they are folded into. (`inst._aux_N`, the field implementations of an instance, are not helpers.) -/
def isSyntaxHelper (n : Name) : Bool :=
  match privateToUserName n with
  | .str _ s => (s.startsWith "_aux_" && (s.splitOn "___").length > 1) || s == "_autoParam"
                || matchPrefix s "_auto_"
  | _ => false

/-- Bitset helpers for the import closure. -/
@[inline] def hasBit (b : ByteArray) (i : Nat) : Bool :=
  i / 8 < b.size && (b.get! (i / 8) >>> (i % 8).toUInt8) &&& 1 == 1

def setBit (b : ByteArray) (i : Nat) : ByteArray :=
  b.set! (i / 8) (b.get! (i / 8) ||| ((1 : UInt8) <<< (i % 8).toUInt8))

def orBits (a b : ByteArray) : ByteArray := Id.run do
  let mut a := a
  for k in [0:b.size] do
    let x := b.get! k
    if x != 0 then a := a.set! k (a.get! k ||| x)
  return a

partial def closureOf (deps : Array (Array Nat)) (nb : Nat) (clo : Array ByteArray) (i : Nat) :
    Array ByteArray := Id.run do
  if clo[i]!.size > 0 then return clo
  let zero := ByteArray.mk (Array.replicate nb 0)
  let mut clo := clo.set! i zero  -- provisional (import cycles cannot occur, but stay finite)
  let mut b := setBit zero i
  for j in deps[i]! do
    -- closures are transitive: if `j` is already in, so is everything `j` imports
    if !hasBit b j then
      clo := closureOf deps nb clo j
      b := orBits b clo[j]!
  return clo.set! i b

/-- v1: transitive import closure of every module as a bitset over module ids (each module contains
itself). Memoised DFS, so it does not rely on `moduleNames` being in import order (it is not at
ATLAS_LEVEL=exported). About 12 MB for Mathlib. -/
def importClosure (env : Environment) : Array ByteArray := Id.run do
  let n := env.header.moduleNames.size
  let mut idx : Std.HashMap Name Nat := {}
  for i in [0:n] do idx := idx.insert env.header.moduleNames[i]! i
  let deps := env.header.moduleData.map fun md => md.imports.filterMap fun imp => idx[imp.module]?
  let mut clo : Array ByteArray := Array.replicate n ByteArray.empty
  for i in [0:n] do clo := closureOf deps ((n + 7) / 8) clo i
  return clo

/-- How a constant relates to the node it is folded into (column 3 of members.tsv). -/
inductive Role where
  | self | ctor | companion | projection | aux | alias | transparent
  deriving BEq, Inhabited

def Role.str : Role → String
  | .self => "self" | .ctor => "ctor" | .companion => "companion" | .projection => "projection"
  | .aux => "aux" | .alias => "alias" | .transparent => "transparent"

def Role.all : Array Role := #[.self, .ctor, .companion, .projection, .aux, .alias, .transparent]

/-- Final folding decision for one constant. `rep` is always a node (a constant whose own `Fold`
has role `self`), or `none` for transparent constants. -/
structure Fold where
  rep  : Option Name
  role : Role
  /-- the merge rule that fired for this constant itself (column 4 of members.tsv) -/
  rule : String
  deriving Inhabited

/-- Rule-code form of a name component: trailing `_<digits>` groups collapse to one `_`
(`match_12` ↦ `match_`, `_simp_1_2` ↦ `_simp_`, `eq_1` ↦ `eq_`), and notation/macro helpers
`_aux_<Module>___macroRules_…` ↦ `_aux_`; other strings are unchanged. -/
def normSuffix (s : String) : String :=
  if s.startsWith "_aux_" then "_aux_" else
  let rec strip (rev : List Char) (k : Nat) (fuel : Nat) : List Char × Nat :=
    match fuel with
    | 0 => (rev, k)
    | fuel + 1 =>
      let rest := rev.dropWhile Char.isDigit
      if rest.length < rev.length && rest.head? == some '_' then strip rest.tail (k + 1) fuel
      else (rev, k)
  let (rev, k) := strip s.toList.reverse 0 s.length
  if k > 0 then String.ofList rev.reverse ++ "_" else s

def lastCode : Name → String
  | .str _ s => normSuffix s
  | .num .. => "num"
  | .anonymous => "anonymous"

/-- Rule code for a constant with `isAuxName`: names the branch of `isAuxName` that matched
(macro scopes; an internal last component, normalised; a `proof_`/`match_`/`unsafe_`/`grind_`
prefix; a reserved name such as `eq_def`/`induct`/`congr_simp`; an internal earlier component). -/
def auxCode (env : Environment) (n : Name) : String :=
  if n.hasMacroScopes then "aux:macro_scopes" else
  match privateToUserName n with
  | .str p s =>
    if s.startsWith "_" || matchPrefix s "eq_" || matchPrefix s "match_" || matchPrefix s "proof_"
       || matchPrefix s "omega_" then "aux:" ++ normSuffix s
    else match ["proof_", "match_", "unsafe_", "grind_"].find? (s.startsWith ·) with
      | some pre => "aux:" ++ pre
      | none =>
        if isReservedName env n then "aux:" ++ normSuffix s
        else if p.isInternalOrNum then "aux:internal_prefix"
        else "aux:" ++ normSuffix s
  | .num .. => "aux:num"
  | .anonymous => "aux:anonymous"

/-- v1: `n` is the projection to a parent `S` of structure `p` that is *not* a subobject (the
second parent of a diamond, `D.toC` for `D extends B, C`): a generated definition rather than a
projection function. Returns the structure. -/
def parentProjOf? (env : Environment) (n : Name) : Option Name :=
  match n with
  | .str s _ =>
    -- [toolchain-sensitive] `getStructureParentInfo` / `StructureParentInfo.projFn`
    if isStructure env s && (getStructureParentInfo env s).any (·.projFn == n) then some s else none
  | _ => none

partial def stripLams (e : Expr) (k : Nat := 0) : Expr × Nat :=
  match e with
  | .lam _ _ b _ => stripLams b (k + 1)
  | .mdata _ b => stripLams b k
  | e => (e, k)

/-- v1: `@[deprecated]` declarations whose value is just another constant `t` (`t`, `@t.{u}`, or
an eta-expansion `fun x₁ … xₖ => t x₁ … xₖ`) are aliases of `t`. -/
def aliasTarget? (env : Environment) (n : Name) (ci : ConstantInfo) : Option Name := do
  -- [toolchain-sensitive] `Linter.deprecatedAttr` (bare `deprecatedAttr` failed to build on 4.36)
  guard (Linter.deprecatedAttr.getParam? env n).isSome
  -- definitions and theorems only (`ConstantInfo.value?` hides theorem values by default)
  let v ← match ci with
    | .defnInfo d => some d.value
    | .thmInfo t => some t.value
    | _ => none
  let (body, k) := stripLams v
  let body := body.consumeMData
  let args := body.getAppArgs
  guard (args.size == k)
  guard <| (List.range k).all fun i => args[i]!.consumeMData == .bvar (k - 1 - i)
  match body.getAppFn.consumeMData with
  | .const t _ => if t != n then some t else none
  | _ => none

/-- v1: the type is `∀ xs, C args` for a class `C` whose type ends in `Prop` (e.g. `Nonempty`), so a
definition of that type is a Prop-valued instance even though it is not a `theorem`. -/
def isPropClassApp (env : Environment) (ty : Expr) : Bool :=
  let isPropSort (e : Expr) : Bool := match e with
    | .sort .zero => true
    | _ => false
  match ty.getForallBody.consumeMData.getAppFn with
  | .const c _ => isClass env c && (env.find? c).any (isPropSort ·.type.getForallBody.consumeMData)
  | _ => false

def kindOf (env : Environment) (isInst : Bool) (n : Name) (ci : ConstantInfo) : String :=
  if isInst then "instance" else
  match ci with
  | .thmInfo _    => "theorem"
  | .axiomInfo _  => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .defnInfo _   => "def"
  | .inductInfo _ => if isClass env n then "class"
                     else if isStructure env n then "structure" else "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

/-- v1: entries of a scoped environment extension that were declared `scoped` (`scoped instance`,
`attribute [scoped simp]`). They are inactive in the imported environment, so `isInstanceCore` and
the global simp set do not see them. -/
-- [toolchain-sensitive] reads `ScopedEnvExtension` internals (`StateStack.scopedEntries`)
def scopedEntries {α β σ : Type} [Inhabited σ] (ext : ScopedEnvExtension α β σ) (env : Environment) :
    Array β :=
  (ext.ext.getState env).scopedEntries.map.fold (init := #[]) fun acc _ bs => bs.foldl (·.push ·) acc

/-! ## Argument-position walk (port of prototype/reference/ArgPositions.lean)

Position classes: 0 explicit, 1 implicit (incl. strict implicit), 2 inst-implicit, 3 unknown
(fallback). Smaller is stronger; nesting composes with `max`. For an application `f a₁ … aₙ` with
`f = .const c`, `aᵢ` is visited at `max cls (class of the i-th leading ∀ binder of c's type)`;
the head `c` itself gets `cls`. Lambda binder types and let types are visited at `max cls 1`;
∀ binder domains, let values and bodies at `cls`. Memo: per walk, the smallest class an `Expr`
has been expanded at, keyed by pointer identity like `Expr.foldConsts` (structural keys went
quadratic on deep terms: the 32-bit `Expr` hash collides heavily on long chains and every
collision costs a deep `Expr.eqv`), so shared DAG subterms are expanded at most once per class. `.proj S i e` records the structure `S` at `max cls 1` (the reference used plain 1).
The walk therefore finds exactly the constants of `Expr.getUsedConstants` (which also counts
`.proj` type names), so the edge set does not depend on the cap; only `pos` does. v1: when the
budget or depth limit is hit, the classes found so far may be weaker than the true ones, so every
edge of that declaration (and everything reached through such a transparent constant) gets 3. -/

structure WalkCfg where
  env      : Environment
  /-- maximum number of (subterm, class) expansions for this declaration -/
  cap      : Nat
  maxDepth : Nat

/-- Pointer identity of an `Expr`. Sound for the memo because every walked subterm stays alive
(it is part of a constant in the environment) for the whole walk; deterministic because the
olean DAG sharing is. -/
structure PtrKey where
  addr : USize
  deriving BEq

instance : Hashable PtrKey where
  hash k := mixHash (hash k.addr) 11400714819323198485

structure WalkSt where
  memo   : Std.HashMap PtrKey Nat := {}
  res    : Std.HashMap Name Nat := {}
  visits : Nat := 0
  capped : Bool := false

abbrev WalkM := StateM WalkSt

@[inline] def noteConst (c : Name) (k : Nat) : WalkM Unit :=
  modify fun s =>
    match s.res[c]? with
    | some k' => if k < k' then { s with res := s.res.insert c k } else s
    | none => { s with res := s.res.insert c k }

/-- `true` = do not expand `e` (already expanded at a class ≤ `k`, or budget/depth exhausted). -/
@[inline] unsafe def skip (cfg : WalkCfg) (e : Expr) (k d : Nat) : WalkM Bool :=
  let key : PtrKey := ⟨ptrAddrUnsafe e⟩
  modifyGet fun s =>
    let fresh := match s.memo[key]? with
      | some k' => k < k'
      | none => true
    if !fresh then (true, s)
    else if s.visits ≥ cfg.cap || d ≥ cfg.maxDepth then (true, { s with capped := true })
    else (false, { s with memo := s.memo.insert key k, visits := s.visits + 1 })

@[inline] def binderClass (bi : BinderInfo) (k : Nat) : Nat :=
  if bi.isInstImplicit then max k 2
  else if bi.isImplicit || bi.isStrictImplicit then max k 1
  else k

unsafe def walk (cfg : WalkCfg) (e : Expr) (k d : Nat) : WalkM Unit := do
  match e with
  | .const c _ => noteConst c k
  | .mdata _ b => walk cfg b k d
  | .app .. =>
    if ← skip cfg e k d then return
    let args := e.getAppArgs
    match e.getAppFn with
    | .const c _ =>
      noteConst c k
      -- binder infos are read syntactically from the leading ∀s of `c`'s type; extra args are explicit
      let mut ty : Expr := match cfg.env.find? c with
        | some ci => ci.type
        | none => .bvar 0
      for a in args do
        match ty.consumeMData with
        | .forallE _ _ b bi =>
          ty := b
          walk cfg a (binderClass bi k) (d + 1)
        | t =>
          ty := t
          walk cfg a k (d + 1)
    | f =>
      walk cfg f k (d + 1)
      for a in args do walk cfg a k (d + 1)
  | .lam _ t b _ =>
    if ← skip cfg e k d then return
    walk cfg t (max k 1) (d + 1)
    walk cfg b k (d + 1)
  | .forallE _ t b _ =>
    if ← skip cfg e k d then return
    walk cfg t k (d + 1)
    walk cfg b k (d + 1)
  | .letE _ t v b _ =>  -- [toolchain-sensitive] 5 fields since the `nondep` flag was added
    if ← skip cfg e k d then return
    walk cfg t (max k 1) (d + 1)
    walk cfg v k (d + 1)
    walk cfg b k (d + 1)
  | .proj s _ b =>
    if ← skip cfg e k d then return
    noteConst s (max k 1)
    walk cfg b k (d + 1)
  | _ => pure ()

/-- Strongest position class per constant used in `es`, the number of expansions, and whether
the budget ran out. If it did, every constant of `es` the walk did not reach gets class 3 (the
plain `getUsedConstants` fallback), so the constant *set* is always exactly that of
`getUsedConstants`. -/
unsafe def walkGroupImpl (cfg : WalkCfg) (es : Array Expr) : Std.HashMap Name Nat × Nat × Bool :=
  let act : WalkM Unit := es.forM fun e => walk cfg e 0 0
  let ((), s) := act.run {}
  if s.capped then
    let res := es.foldl (init := s.res) fun r e =>
      e.getUsedConstants.foldl (init := r) fun r c => if r.contains c then r else r.insert c 3
    (res, s.visits, true)
  else (s.res, s.visits, false)

@[implemented_by walkGroupImpl]
opaque walkGroup (cfg : WalkCfg) (es : Array Expr) : Std.HashMap Name Nat × Nat × Bool

/-! ## Extraction state -/

structure St where
  foldMemo  : Std.HashMap Name Fold := {}
  nodeId    : Std.HashMap Name Nat := {}
  /-- import closure of every module (bitsets over module ids), set once before folding -/
  closure   : Array ByteArray := #[]
  /-- transparent (or shared auxiliary) constant ↦ the nodes it stands for, packed `id * 4 + pos`,
  sorted by id -/
  transMemo : Std.HashMap Name (Array Nat) := {}
  transEntries : Nat := 0
  /-- memoised constants whose walk (or the walk of one they pass through) hit the cap: their
  entries all have pos 3 -/
  taintedTrans : Std.HashSet Name := {}
  /-- set while merging when a tainted constant was passed through -/
  taint        : Bool := false
  /-- expansions of all transparent / shared-auxiliary walks so far -/
  transVisits  : Nat := 0
  cycles       : Nat := 0
  dangling     : Nat := 0

abbrev M := StateT St CoreM

/-- The module a constant comes from (the first module listing it). -/
def modOf (env : Environment) (n : Name) : Option Nat := (env.getModuleIdxFor? n).map (·.toNat)

/-- v1: nearest existing name prefix of `n` that `n`'s module can see (its own module or one it
imports, transitively). Without the visibility check a helper could fold into an unrelated
declaration of a later module. Stops at a `_private.M.0` prefix. -/
partial def nearestVisiblePrefix (env : Environment) (clo : Array ByteArray) (n : Name) :
    Option Name :=
  let mi? := modOf env n
  let visible (p : Name) : Bool := match mi?, modOf env p with
    | some i, some j => i == j || (clo[i]?.any (hasBit · j))
    | _, _ => true
  let rec go (m : Name) : Option Name :=
    match m.getPrefix with
    | .anonymous => none
    | p => if isPrivatePrefix p then none
           else if env.contains p && visible p then some p else go p
  go n

/-- The first merge step for a constant (prototype `representative`, one level deep). -/
inductive Step where
  | self
  | to (target : Name) (role : Role) (rule : String)
  | none (rule : String)

/-- v1: a name-rule companion is generated, not human-written: it has no declaration range, or the
range of its owner (the inductive, or the constructor or its inductive). -/
def generatedRange (env : Environment) (n owner : Name) : M Bool := do
  let some rn ← findDeclarationRanges? n | return true
  let mut owners := #[owner]
  if let some (.ctorInfo v) := env.find? owner then owners := owners.push v.induct
  for o in owners do
    if let some ro ← findDeclarationRanges? o then
      if ro.range == rn.range then return true
  return false

def firstStep (n : Name) : M Step := do
  let env ← getEnv
  let clo := (← get).closure
  let toPrefix (role : Role) (rule : String) : Step :=
    match nearestVisiblePrefix env clo n with
    | some p => .to p role rule
    | none => .none rule
  let some ci := env.find? n | return .none "missing"
  match ci with
  | .ctorInfo v => return .to v.induct .ctor "ctor"
  | .recInfo _ => return toPrefix .companion "rec"
  | _ =>
    if let some info := env.getProjectionFnInfo? n then
      return match env.find? info.ctorName with
        | some (.ctorInfo cv) => .to cv.induct .projection "proj"
        | _ => .self
    if let some s := parentProjOf? env n then return .to s .projection "parent-proj"
    if isMatcherCore env n then return toPrefix .aux "aux:match_"
    if isAuxRecursor env n || isNoConfusion env n then
      return toPrefix .companion ("companion:" ++ lastCode n)
    if let some (owner, code) := companionByName? env n then
      if ← generatedRange env n owner then return toPrefix .companion code
    if isAuxName env n then return toPrefix .aux (auxCode env n)
    return .self

/-- Final folding decision (memoised). Unlike the prototype, a constant that steps to `t` gets
`t`'s *final* representative, so a representative is always a node (the prototype left 132
representatives on core pointing at constants that were themselves merged away). -/
partial def fold (n : Name) : M Fold := do
  if let some f := (← get).foldMemo[n]? then
    if f.rule == "cycle" then modify fun s => { s with cycles := s.cycles + 1 }
    return f
  -- provisional entry: a (never observed) cycle resolves to "transparent", which is always safe
  modify fun s => { s with foldMemo := s.foldMemo.insert n { rep := none, role := .transparent, rule := "cycle" } }
  let env ← getEnv
  let f ← match ← firstStep n with
    | .none rule => pure { rep := none, role := .transparent, rule }
    | .to t role rule => do
      let ft ← fold t
      pure <| match ft.rep with
        | some r => { rep := some r, role, rule }
        | none => { rep := none, role := .transparent, rule }
    | .self => selfFold env
  modify fun s => { s with foldMemo := s.foldMemo.insert n f }
  return f
where
  selfFold (env : Environment) : M Fold := do
    -- v1: deprecated aliases fold into their target
    if let some ci := env.find? n then
      if let some t := aliasTarget? env n ci then
        if let some r := (← fold t).rep then
          return { rep := some r, role := .alias, rule := "alias" }
    -- Declarations generated *by* another declaration's command (deriving handlers, Mathlib's
    -- `simps`/`reassoc`/... when nested under the source name) share the source's declaration
    -- range; merge them into that name-prefix parent (v1: of the same module, since a
    -- DeclarationRange carries no file).
    if let some p := nearestVisiblePrefix env (← get).closure n then
      if modOf env p == modOf env n then
        if let some rn ← findDeclarationRanges? n then
          if let some rp ← findDeclarationRanges? p then
            if rn.range == rp.range then
              return match (← fold p).rep with
                | some r => { rep := some r, role := .aux, rule := "prefix-range" }
                | none => { rep := none, role := .transparent, rule := "prefix-range" }
    return { rep := some n, role := .self, rule := "self" }

@[inline] def mergeMin (acc : Std.HashMap Nat Nat) (t k : Nat) : Std.HashMap Nat Nat :=
  match acc[t]? with
  | some k' => if k < k' then acc.insert t k else acc
  | none => acc.insert t k

mutual
/-- Merge the nodes reached through constant `u`, used at position class `k`, into `acc`. A
constant with a node contributes that node at class `k`; a transparent constant contributes the
nodes it stands for, at `max k (their class inside it)`. v1: so does a shared auxiliary
(`isSharedAux`) whose node is not `self`, the node being built (`none` inside a transparent
constant), while a matcher of another node contributes nothing (`isMatcherLike`). -/
partial def mergeUse (cfg : WalkCfg) (acc : Std.HashMap Nat Nat) (u : Name) (k : Nat)
    (self : Option Nat) (visiting : NameSet) : M (Std.HashMap Nat Nat) := do
  match (← fold u).rep with
  | some r =>
    match (← get).nodeId[r]? with
    | some i =>
      -- (a shared auxiliary or matcher that is a node itself is used like any node)
      if self == some i || r == u then return mergeMin acc i k
      else if isSharedAux cfg.env u then mergeThrough cfg acc u k visiting
      else if isMatcherLike cfg.env u then return acc
      else return mergeMin acc i k
    | none => modify (fun s => { s with dangling := s.dangling + 1 }); return acc
  | none => mergeThrough cfg acc u k visiting

partial def mergeThrough (cfg : WalkCfg) (acc : Std.HashMap Nat Nat) (u : Name) (k : Nat)
    (visiting : NameSet) : M (Std.HashMap Nat Nat) := do
  let mut acc := acc
  for p in ← transTargets cfg u visiting do
    acc := mergeMin acc (p / 4) (max k (p % 4))
  return acc

/-- Nodes a transparent (or shared auxiliary) constant stands for (from its type and value),
memoised in `transMemo`. `visiting` breaks cycles (as in the prototype). Sets `taint` if the
result has unknown positions (its walk, or that of a constant it passes through, hit the cap). -/
partial def transTargets (cfg : WalkCfg) (d : Name) (visiting : NameSet) : M (Array Nat) := do
  let st ← get
  if let some s := st.transMemo[d]? then
    if st.taintedTrans.contains d then modify fun s => { s with taint := true }
    return s
  if visiting.contains d then return #[]
  let some ci := cfg.env.find? d | return #[]
  let es := match ci.value? (allowOpaque := true) with
    | some v => #[ci.type, v]
    | none => #[ci.type]
  let (pos, visits, capped) := walkGroup cfg es
  let outer := st.taint
  modify fun s => { s with taint := false, transVisits := s.transVisits + visits }
  let visiting := visiting.insert d
  let mut acc : Std.HashMap Nat Nat := {}
  for (u, k) in pos do
    if u != d then acc ← mergeUse cfg acc u k none visiting
  let tainted := capped || (← get).taint
  let arr := (acc.toArray.map fun (t, k) => t * 4 + (if tainted then 3 else k)).qsort (· < ·)
  modify fun s => { s with transMemo := s.transMemo.insert d arr,
                           transEntries := s.transEntries + arr.size,
                           taint := outer || tainted,
                           taintedTrans := if tainted then s.taintedTrans.insert d else s.taintedTrans }
  return arr
end

/-- What a folded member `m` (≠ the node) contributes to its node's value dependencies. -/
inductive MemberUse where
  | skip
  /-- the statement only -/
  | stmt
  /-- value and statement -/
  | full
  deriving BEq

/-- Members contribute their value and statement (constructor field types, aux lemma statements,
the body of `D.toC`, ...) except:
- companions (recursor, casesOn, noConfusion, ...), matchers, projection functions and aliases:
  their dependencies are noise or duplicate the node's own;
- v1: members of another module than the node (equation lemmas realized later, macro-scoped
  helpers folded across modules): their dependencies are not the node's and can lie outside the
  node module's imports;
- v1: notation/autoParam helpers (`Syntax` values) and unsafe members of a safe node
  (`ctorIdx._impl` would give every inductive an edge to `getObjTagNat`);
- v1: reserved-name members (`eq_N`, `eq_def`, `induct`, `congr_simp`, `splitter`, ...)
  contribute their statement only: their proofs are equation-compiler plumbing, and which of them
  exist depends on later use. -/
def memberUse (env : Environment) (sameModule nodeUnsafe : Bool) (m : Name) (mci : ConstantInfo)
    (f : Fold) : MemberUse :=
  if !sameModule then .skip
  else if f.role == .companion || f.role == .alias || isMatcherCore env m || env.isProjectionFn m then .skip
  else if isSyntaxHelper m || (mci.isUnsafe && !nodeUnsafe) then .skip
  else if isReservedName env m then .stmt
  else .full

/-! ## Small helpers (char-list based, to stay clear of the String API churn between toolchains) -/

def splitOnChar (s : String) (c : Char) : List String :=
  let rec go (cs cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] => (String.ofList cur.reverse :: acc).reverse
    | x :: xs => if x == c then go xs [] (String.ofList cur.reverse :: acc) else go xs (x :: cur) acc
  go s.toList [] []

def trimWs (cs : List Char) : List Char :=
  ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- trim and collapse every whitespace run to one space -/
def collapseWs (cs : List Char) : List Char :=
  let rec go (cs : List Char) (prevWs : Bool) (acc : List Char) : List Char :=
    match cs with
    | [] => acc.reverse
    | c :: cs => if c.isWhitespace then go cs true acc
                 else go cs false (c :: (if prevWs && !acc.isEmpty then ' ' :: acc else acc))
  go cs false []

def capTitle (cs : List Char) : Option String :=
  if cs.isEmpty then none
  else if cs.length > 120 then some (String.ofList (cs.take 119) ++ "…")
  else some (String.ofList cs)

def isBlankLine (l : String) : Bool := l.toList.all Char.isWhitespace

/-- ATX heading of a Markdown line (`# Title`, up to `######`): its level and text. The closing
`#` run is removed only if preceded by whitespace (CommonMark: `# Notes on C#` keeps the `#`). -/
def headingText? (line : String) : Option (Nat × List Char) :=
  let cs := line.toList.dropWhile (· == ' ')
  let hashes := cs.takeWhile (· == '#')
  if hashes.isEmpty || hashes.length > 6 then none else
  match cs.drop hashes.length with
  | c :: rest =>
    if c == ' ' || c == '\t' then
      let rev := (trimWs rest).reverse
      let closing := rev.takeWhile (· == '#')
      let before := rev.drop closing.length
      let t := if closing.isEmpty then rev.reverse
               else if before.isEmpty then []
               else if before.head!.isWhitespace then before.reverse
               else rev.reverse
      let t := collapseWs t
      if t.isEmpty then none else some (hashes.length, t)
    else none
  | [] => none

/-- Lines of a Markdown text with fenced code blocks (``` or ~~~, up to the closing fence) replaced
by blank lines, so that neither headings nor sentences are taken from code. -/
def unfencedLines (doc : String) : List String :=
  let fenceOf (l : String) : Option Char :=
    let t := l.toList.dropWhile (· == ' ')
    if (t.takeWhile (· == '`')).length ≥ 3 then some '`'
    else if (t.takeWhile (· == '~')).length ≥ 3 then some '~'
    else none
  let rec go (ls : List String) (open? : Option Char) (acc : List String) : List String :=
    match ls with
    | [] => acc.reverse
    | l :: rest =>
      match open? with
      | some c => go rest (if fenceOf l == some c then none else open?) ("" :: acc)
      | none => match fenceOf l with
        | some c => go rest (some c) ("" :: acc)
        | none => go rest none (l :: acc)
  go (splitOnChar doc '\n') none []

/-- A Markdown list item line (`- x`, `* x`, `+ x`, `1. x`, `1) x`): it interrupts a paragraph. -/
def isListItem (line : String) : Bool :=
  match line.toList.dropWhile (· == ' ') with
  | c :: ' ' :: _ => c == '-' || c == '*' || c == '+'
  | cs =>
    let ds := cs.takeWhile Char.isDigit
    !ds.isEmpty && match cs.drop ds.length with
      | c :: ' ' :: _ => c == '.' || c == ')'
      | _ => false

/-- Up to and including the first `.`, `?` or `!` that is followed by whitespace or the end. -/
def cutSentence (cs : List Char) : List Char :=
  let rec go (cs : List Char) (acc : List Char) : List Char :=
    match cs with
    | [] => acc.reverse
    | c :: rest =>
      if (c == '.' || c == '?' || c == '!') && (rest.head?.all Char.isWhitespace) then (c :: acc).reverse
      else go rest (c :: acc)
  go cs []

/-- First sentence of the first paragraph (it ends at a blank line, a heading or a list item): up
to the first `.`, `?` or `!` followed by whitespace or the end of the paragraph. -/
def firstSentence (lines : List String) : List Char :=
  let lines := lines.dropWhile isBlankLine
  let para := match lines with
    | [] => []
    | l :: rest => if (headingText? l).isSome then [] else
      l :: rest.takeWhile fun l => !isBlankLine l && (headingText? l).isNone && !isListItem l
  cutSentence (collapseWs (String.intercalate " " para).toList)

/-- Module title (v1 rules). Only the first non-blank module doc is considered, and only if it
starts before the module's first declaration (`firstDeclLine`): later `/-! ## section -/` docs
are section dividers, not titles. Code fences are ignored. Its first level-1 heading wins; else a
heading on its first line (any level); else its first sentence. Whitespace collapsed, at most 120
characters (truncated ones end in `…`). -/
def docTitle (docs : Array ModuleDoc) (firstDeclLine : Option Nat) : Option String := do
  let d ← docs.find? fun d => d.doc.toList.any (!·.isWhitespace)
  if let some l := firstDeclLine then guard (d.declarationRange.pos.line < l)
  let lines := unfencedLines d.doc
  match lines.findSome? fun l => (headingText? l).bind fun (lvl, t) => if lvl == 1 then some t else none with
  | some h => capTitle h
  | none =>
    match (lines.dropWhile isBlankLine).head?.bind headingText? with
    | some (_, h) => capTitle h
    | none => capTitle (firstSentence lines)

/-- A CommonMark code span for `s`: a backtick fence one longer than the longest backtick run in
`s`, padded with a space on both sides when `s` starts or ends with a backtick. -/
def codeSpan (s : String) : String :=
  let (_, longest) := s.foldl (init := (0, 0)) fun (cur, best) c =>
    if c == '`' then (cur + 1, max best (cur + 1)) else (0, best)
  let fence := "".pushn '`' (longest + 1)
  let pad := if s.startsWith "`" || s.endsWith "`" then " " else ""
  fence ++ pad ++ s ++ pad ++ fence

/-- Plain text of Verso inline content, so titles read like those from Markdown docs: code keeps
backticks (`codeSpan`), math gets `$…$` / `$$…$$`; emphasis, links and roles keep only their text,
images their alt text; footnotes are dropped. Escapes are already resolved by the Verso parser. -/
partial def versoInlineText {i : Type} : Doc.Inline i → String
  | .text s => s
  | .emph c | .bold c | .concat c | .link c _ | .other _ c => String.join (c.toList.map versoInlineText)
  | .code s => codeSpan s
  | .math .inline s => "$" ++ s ++ "$"
  | .math .display s => "$$" ++ s ++ "$$"
  | .linebreak _ => " "
  | .footnote _ _ => ""
  | .image alt _ => alt

/-- Inline content as title characters: whitespace runs (line breaks too) collapsed, trimmed. -/
def versoInlinesTitle {i : Type} (c : Array (Doc.Inline i)) : List Char :=
  collapseWs (String.join (c.toList.map versoInlineText)).toList

/-- A Verso section title as title characters. Verso keeps a closing `#` run as text (`# Title ##`
has the title "Title ##"); it is removed here when it follows whitespace, as `headingText?` does for
Markdown (CommonMark), so `# Notes on C#` keeps its `#`. -/
def versoSectionTitle {i b p : Type} (part : Doc.Part i b p) : List Char :=
  let cs := versoInlinesTitle part.title
  let r := cs.reverse
  let hs := r.takeWhile (· == '#')
  if hs.isEmpty then cs
  else match r.drop hs.length with
    | [] => []
    | c :: _ => if c.isWhitespace then collapseWs (r.drop hs.length).reverse else cs

/-- Whether a Verso block has source content: an empty container (`Block.empty`, which the `{open}`
and `{set_option}` doc commands leave) does not; a code block does, as in Markdown. -/
partial def versoBlockNonBlank {i b : Type} : Doc.Block i b → Bool
  | .para c => !c.isEmpty
  | .code _ => true
  | .ul items | .ol _ items => !items.isEmpty
  | .dl items => !items.isEmpty
  | .blockquote c | .concat c | .other _ c => c.any versoBlockNonBlank

/-- The first paragraph of a Verso block sequence in reading order, as `docTitle`'s Markdown rule
reads it: code blocks are skipped (Markdown blanks fenced code), a list or description list
contributes its first item's text without the marker, block quotes and other containers their
first paragraph; paragraphs without visible text (a lone footnote reference) are skipped. -/
partial def versoFirstPara? {i b : Type} (blocks : Array (Doc.Block i b)) : Option (Array (Doc.Inline i)) :=
  blocks.findSome? fun
    | .para c => if (versoInlinesTitle c).isEmpty then none else some c
    | .code _ => none
    | .ul items | .ol _ items => items.findSome? (versoFirstPara? ·.contents)
    | .dl items => items.findSome? fun it => if (versoInlinesTitle it.term).isEmpty then none else some it.term
    | .blockquote c | .concat c | .other _ c => versoFirstPara? c

/-- Module title from Verso module docs (`set_option doc.verso true`: stored by
`versoModuleDocExt`, read with `getVersoModuleDoc?`), with `docTitle`'s rules applied to the
snippet structure instead of re-parsed Markdown text, so literal `#`, ``` or ~~~ in Verso text never
act as headings or fences: the first non-blank snippet, only if it starts before the first
declaration; its first level-0 section (`#`) wins; else its first paragraph's first sentence; else
(no paragraph, only sections) its first section. Verso header level n is Markdown level n+1. -/
def versoTitle (snips : Array VersoModuleDocs.Snippet) (firstDeclLine : Option Nat) : Option String := do
  let s ← snips.find? fun s => !s.sections.isEmpty || s.text.any versoBlockNonBlank
  if let some l := firstDeclLine then guard (s.declarationRange.pos.line < l)
  match s.sections.find? (·.1 == 0) with
  | some (_, _, p) => capTitle (versoSectionTitle p)
  | none =>
    match versoFirstPara? s.text with
    | some c => capTitle (cutSentence (versoInlinesTitle c))
    | none => do let (_, _, p) ← s.sections[0]?; capTitle (versoSectionTitle p)

/-- Module title from whichever kind of module doc the module has. Lean rejects mixing the two in
one module ("Can't add Verso-format module docs because there is already Markdown-format content
present", and the converse), so Verso snippets, when present, are the module's docs. -/
def moduleTitle (env : Environment) (mod : Name) (firstDeclLine : Option Nat) : Option String :=
  let vs := (getVersoModuleDoc? env mod).getD #[]
  if vs.isEmpty then (getModuleDoc? env mod).bind (docTitle · firstDeclLine)
  else versoTitle vs firstDeclLine

def jstr (s : String) : String := (Json.str s).compress
def jbool (b : Bool) : String := if b then "true" else "false"
def jnull? (s : Option String) : Json := match s with | some s => .str s | none => .null

/-- TSV fields never contain TAB/LF/CR in practice; if one ever did, it is written as `\t`/`\n`/`\r`
and counted in unit.json `counts.tsv_escaped`. -/
def tsvField (s : String) : String × Bool :=
  if s.any (fun c => c == '\t' || c == '\n' || c == '\r') then
    (String.join (s.toList.map fun c =>
      if c == '\t' then "\\t" else if c == '\n' then "\\n" else if c == '\r' then "\\r" else c.toString), true)
  else (s, false)

/-- A field of /proc/self/status in kB (Linux only; `none` elsewhere). -/
def procStatusKB (key : String) : IO (Option Nat) := do
  try
    let txt ← IO.FS.readFile "/proc/self/status"
    for line in splitOnChar txt '\n' do
      if line.startsWith (key ++ ":") then
        return String.toNat? (String.ofList (line.toList.filter Char.isDigit))
    return none
  catch _ => return none

def msJson (ns : Nat) : Json := .num ⟨Int.ofNat (ns / 1000), 3⟩

/-- Buffered output file: lines are accumulated and written in ~1 MiB chunks. -/
structure Out where
  h   : IO.FS.Handle
  buf : String := ""
  /-- nanoseconds spent in actual writes -/
  ns  : Nat := 0

def Out.flush (o : Out) : IO Out := do
  if o.buf.isEmpty then return o
  let t0 ← IO.monoNanosNow
  o.h.putStr o.buf
  let t1 ← IO.monoNanosNow
  return { o with buf := "", ns := o.ns + (t1 - t0) }

@[inline] def Out.add (o : Out) (s : String) : IO Out := do
  let o := { o with buf := o.buf ++ s }
  if o.buf.utf8ByteSize ≥ 1048576 then o.flush else return o

def Out.close (o : Out) : IO Nat := do
  let o ← o.flush
  o.h.flush
  return o.ns

/-! ## Run -/

structure Config where
  outDir    : System.FilePath
  roots     : Array String
  level     : OLeanLevel
  typeOnly  : Bool
  cap       : Nat
  maxDepth  : Nat
  maxAxioms : Nat
  every     : Nat
  importMs  : Nat
  unitMeta  : List (String × Json)

structure DeclStat where
  name     : Name
  ns       : Nat
  subterms : Nat
  capped   : Bool

def DeclStat.json (s : DeclStat) : Json :=
  Json.mkObj [("name", toString s.name), ("ms", msJson s.ns), ("subterms", s.subterms),
              ("capped", s.capped)]

/-- keep (approximately) the top 20 by `key`, ties broken by insertion order -/
def pushTop (arr : Array DeclStat) (x : DeclStat) (key : DeclStat → Nat) : Array DeclStat :=
  let arr := arr.push x
  if arr.size > 200 then ((arr.qsort fun a b => key a > key b).toList.take 20).toArray else arr

def topJson (arr : Array DeclStat) (key : DeclStat → Nat) : Json :=
  Json.arr (((arr.qsort fun a b => key a > key b).toList.take 20).map DeclStat.json).toArray

def levelStr : OLeanLevel → String
  | .private => "private" | .server => "server" | .exported => "exported"

def run (cfg : Config) : M UInt32 := do
  let env ← getEnv
  let tStart ← IO.monoNanosNow
  let nMods := env.header.moduleNames.size
  let wcfg : WalkCfg := { env, cap := cfg.cap, maxDepth := cfg.maxDepth }
  IO.FS.createDirAll cfg.outDir
  let mkOut (f : String) : IO Out := do return { h := ← IO.FS.Handle.mk (cfg.outDir / f) .write }
  -- 0. stale M0 outputs would be confusing next to the v1 files (main already removed unit.json
  -- and summary.json before the import)
  for f in ["edges.jsonl", "transparent.txt", "unit.json", "summary.json"] do
    if ← System.FilePath.pathExists (cfg.outDir / f) then IO.FS.removeFile (cfg.outDir / f)
  modify fun s => { s with closure := importClosure env }

  -- 1. fold every constant; nodes get ids in module order, then constNames order. Constants that
  -- Lean realizes on demand (`dite.congr_simp`, `List.drop.eq_2`, ...) can be listed in the
  -- constNames of several modules; each kernel name is attributed to its first module only.
  let mut firstMod : Std.HashMap Name Nat := {}
  let mut nConst : Array Nat := (List.replicate nMods 0).toArray
  let mut nodes : Array (Name × Nat) := #[]
  let mut nodeRanges : Array (Option DeclarationRanges) := #[]
  -- first line of a node declaration per module (0 = none): module docs after it are not titles
  let mut firstLine : Array Nat := (List.replicate nMods 0).toArray
  let mut members : Std.HashMap Name (Array Name) := {}
  let mut nTotal := 0
  let mut nDup := 0
  let mut nAxioms := 0
  for i in [0:nMods] do
    for n in env.header.moduleData[i]!.constNames do
      if firstMod.contains n then
        nDup := nDup + 1
        continue
      firstMod := firstMod.insert n i
      nConst := nConst.modify i (· + 1)
      nTotal := nTotal + 1
      if env.find? n matches some (.axiomInfo _) then nAxioms := nAxioms + 1
      let f ← fold n
      if let some r := f.rep then
        if r == n then
          let id := nodes.size
          modify fun s => { s with nodeId := s.nodeId.insert n id }
          nodes := nodes.push (n, i)
          let rg ← findDeclarationRanges? n
          nodeRanges := nodeRanges.push rg
          if let some rg := rg then
            let l := rg.range.pos.line
            if firstLine[i]! == 0 || l < firstLine[i]! then firstLine := firstLine.set! i l
        members := members.alter r fun | none => some #[n] | some a => some (a.push n)
  IO.eprintln s!"[atlas-extract] folded {nTotal} constants into {nodes.size} nodes ({nDup} repeated constNames entries skipped)"

  -- 2. modules.jsonl
  let mut modIdx : Std.HashMap Name Nat := {}
  for i in [0:nMods] do modIdx := modIdx.insert env.header.moduleNames[i]! i
  let mut oMod ← mkOut "modules.jsonl"
  let mut nTitled := 0
  for i in [0:nMods] do
    let name := env.header.moduleNames[i]!
    let md := env.header.moduleData[i]!
    let mut seen : Std.HashSet (Nat × Bool × Bool) := {}
    let mut imps : Array String := #[]
    for imp in md.imports do  -- [toolchain-sensitive] `Import.isExported`/`isMeta` (module system)
      if let some j := modIdx[imp.module]? then
        unless seen.contains (j, imp.isExported, imp.isMeta) do
          seen := seen.insert (j, imp.isExported, imp.isMeta)
          imps := imps.push s!"[{j},{jbool imp.isExported},{jbool imp.isMeta}]"
    -- [toolchain-sensitive] `getModuleDoc?` / `ModuleDoc.declarationRange`, and for files with
    -- `set_option doc.verso true` `getVersoModuleDoc?` / `VersoModuleDocs.Snippet` / `Doc.Inline`,
    -- `Doc.Block`, `Doc.Part`, `Doc.MathMode`, `Doc.ListItem`, `Doc.DescItem` (identical in v4.36.0,
    -- v4.37.0-rc2 and lean4 master of 2026-12-11); module docs of both kinds are stored only at the server/private olean
    -- level, so every title is null with ATLAS_LEVEL=exported
    let firstDecl := if firstLine[i]! == 0 then none else some firstLine[i]!
    let title := moduleTitle env name firstDecl
    if title.isSome then nTitled := nTitled + 1
    oMod ← oMod.add s!"\{\"i\":{i},\"name\":{jstr name.toString},\"pkg\":{jstr name.getRoot.toString},\"n_const\":{nConst[i]!},\"doc_title\":{(jnull? title).compress},\"imports\":[{",".intercalate imps.toList}]}\n"
  let mut writeNs ← oMod.close

  -- 3. members.tsv (every kernel constant exactly once, in module/constNames order)
  let mut oMem ← mkOut "members.tsv"
  let mut roleCounts : Std.HashMap String Nat := {}
  let mut nTransparent := 0
  let mut nEscaped := 0
  for i in [0:nMods] do
    for n in env.header.moduleData[i]!.constNames do
      if firstMod[n]? != some i then continue
      let f ← fold n
      let ids := (← get).nodeId
      let repI : Int := match f.rep with
        | some r => (ids[r]?.map Int.ofNat).getD (-1)
        | none => -1
      if f.rep.isNone then nTransparent := nTransparent + 1
      roleCounts := roleCounts.alter f.role.str fun c => some (c.getD 0 + 1)
      let unsafeFlag := if (env.find? n).any (·.isUnsafe) then "unsafe" else ""
      let (nm, e1) := tsvField n.toString
      let (rule, e2) := tsvField f.rule
      if e1 || e2 then nEscaped := nEscaped + 1
      oMem ← oMem.add s!"{nm}\t{repI}\t{f.role.str}\t{rule}\t{unsafeFlag}\t{i}\n"
  writeNs := writeNs + (← oMem.close)

  -- 4. nodes.jsonl + edges.tsv
  -- simp lemmas in any direction (`@[simp ←]` is a separate `Origin`), `@[simp] def`s (unfolded by
  -- simp), and `scoped` ones; instances including `scoped` ones
  let simpSt := simpExtension.getState env
  let mut scopedSimp : NameSet := {}
  for e in scopedEntries simpExtension env do
    match e with
    | .thm t => if let .decl d _ _ := t.origin then scopedSimp := scopedSimp.insert d
    | .toUnfold d | .toUnfoldThms d _ => scopedSimp := scopedSimp.insert d
  let mut scopedInst : NameSet := {}
  for e in scopedEntries Meta.instanceExtension env do
    if let some d := e.globalName? then scopedInst := scopedInst.insert d
  let isSimp (d : Name) : Bool :=
    simpSt.lemmaNames.contains (.decl d) || simpSt.lemmaNames.contains (.decl d (inv := true))
    || simpSt.toUnfold.contains d || simpSt.toUnfoldThms.contains d || scopedSimp.contains d
  let sorryId? := (← get).nodeId[``sorryAx]?
  let mut oN ← mkOut "nodes.jsonl"
  let mut oE ← mkOut "edges.tsv"
  let mut nEdges := 0
  let mut sideCounts : Array Nat := #[0, 0, 0, 0]
  let mut posCounts : Array Nat := #[0, 0, 0, 0]
  let mut nCapped := 0
  let mut nSorry := 0
  let mut nParents := 0
  let mut nodeVisits := 0
  let mut slow : Array DeclStat := #[]
  let mut large : Array DeclStat := #[]
  let mut nextReport := cfg.every
  for id in [0:nodes.size] do
    let (n, mi) := nodes[id]!
    if cfg.every > 0 && mi ≥ nextReport then
      nextReport := (mi / cfg.every + 1) * cfg.every
      let rss ← procStatusKB "VmRSS"
      let st ← get
      IO.eprintln s!"[atlas-extract] modules {mi}/{nMods} nodes {id}/{nodes.size} edges {nEdges} transMemo {st.transMemo.size} ({st.transEntries} entries) rss_mb {(rss.map (toString <| · / 1024)).getD "n/a"}"
    let some ci := env.find? n | continue
    let t0 ← IO.monoNanosNow
    let tv0 := (← get).transVisits
    modify fun s => { s with taint := false }
    let mems := members.getD n #[]
    -- statement-level deps: own type
    let (tyPos, tyVisits, tyCapped) := walkGroup wcfg #[ci.type]
    let mut tyAcc : Std.HashMap Nat Nat := {}
    for (u, k) in tyPos do tyAcc ← mergeUse wcfg tyAcc u k (some id) {}
    -- value-level deps: own value + what the members contribute (see `memberUse`)
    let mut valAcc : Std.HashMap Nat Nat := {}
    let mut vVisits := 0
    let mut vCapped := false
    if !cfg.typeOnly then
      let mut es : Array Expr := #[]
      for m in mems do
        let some mci := env.find? m | continue
        if m == n then
          if let some v := mci.value? (allowOpaque := true) then es := es.push v
          continue
        match memberUse env (firstMod[m]? == some mi) ci.isUnsafe m mci (← fold m) with
        | .skip => pure ()
        | .stmt => es := es.push mci.type
        | .full =>
          if let some v := mci.value? (allowOpaque := true) then es := es.push v
          es := es.push mci.type  -- ctor field types, aux lemma statements
      let (vPos, v, c) := walkGroup { wcfg with cap := cfg.cap - tyVisits } es
      vVisits := v
      vCapped := c
      for (u, k) in vPos do valAcc ← mergeUse wcfg valAcc u k (some id) {}
    -- positions are unknown (3) for every edge if this walk or a transparent walk hit the cap
    let capped := tyCapped || vCapped || (← get).taint
    if capped then nCapped := nCapped + 1
    nodeVisits := nodeVisits + tyVisits + vVisits
    -- edges: one row per target node, side = 1·type + 2·value, pos = strongest class overall
    let mut comb : Std.HashMap Nat Nat := {}
    for (t, k) in tyAcc do
      if t != id then comb := comb.insert t (4 + k)
    for (t, k) in valAcc do
      if t != id then
        comb := match comb[t]? with
          | some p => comb.insert t (12 + min k (p % 4))
          | none => comb.insert t (8 + k)
    let rows := (comb.toArray.map fun (t, p) => t * 16 + p).qsort (· < ·)
    let mut chunk := ""
    for r in rows do
      let side := (r % 16) / 4
      let pos := if capped then 3 else r % 4
      chunk := chunk ++ s!"{id}\t{r / 16}\t{side}\t{pos}\n"
      sideCounts := sideCounts.modify side (· + 1)
      posCounts := posCounts.modify pos (· + 1)
    nEdges := nEdges + rows.size
    oE ← oE.add chunk
    -- node record
    let usesSorry := sorryId?.any fun s => s != id && (tyAcc.contains s || valAcc.contains s)
    if usesSorry then nSorry := nSorry + 1
    let ranges := nodeRanges[id]!
    let hasDoc := (← findInternalDocString? env n).isSome  -- 4.36: `Option (String ⊕ VersoDocString)`
    let isStruct := isStructure env n
    let isInst := isInstanceCore env n || scopedInst.contains n
    let user := privateToUserName n
    let mut line := s!"\{\"i\":{id},\"name\":{jstr n.toString}"
    if user != n then line := line ++ s!",\"display_name\":{jstr user.toString}"
    line := line ++ s!",\"kind\":{jstr (kindOf env isInst n ci)},\"m\":{mi}"
    line := line ++ match ranges with
      | some r => s!",\"range\":[{r.range.pos.line},{r.range.pos.column},{r.range.endPos.line},{r.range.endPos.column}],\"sel\":[{r.selectionRange.pos.line},{r.selectionRange.pos.column}]"
      | none => ",\"range\":null,\"sel\":null"
    line := line ++ s!",\"has_doc\":{jbool hasDoc},\"n_members\":{mems.size}"
    let propInst := isInst && (ci matches .thmInfo _ || isPropClassApp env ci.type)
    line := line ++ s!",\"fl\":\{\"simp\":{jbool (isSimp n)},\"private\":{jbool (isPrivateName n)},\"meta\":{jbool (isMarkedMeta env n)},\"instance\":{jbool isInst},\"prop_instance\":{jbool propInst},\"class\":{jbool (isClass env n)},\"structure\":{jbool isStruct},\"uses_sorry\":{jbool usesSorry}}"
    -- [toolchain-sensitive] `DeprecationEntry.newName?`/`since?`
    line := line ++ match Linter.deprecatedAttr.getParam? env n with
      | some e => s!",\"dep\":\{\"to\":{(jnull? (e.newName?.map toString)).compress},\"since\":{(jnull? e.since?).compress}}"
      | none => ",\"dep\":null"
    if isStruct then
      let mut ps : Array Nat := #[]
      for p in getStructureParentInfo env n do  -- [toolchain-sensitive] `extends` parents, in order
        if let some r := (← fold p.structName).rep then
          if let some j := (← get).nodeId[r]? then
            if j != id && !ps.contains j then ps := ps.push j
      nParents := nParents + ps.size
      line := line ++ s!",\"parents\":[{",".intercalate (ps.toList.map toString)}]"
    oN ← oN.add (line ++ "}\n")
    let t1 ← IO.monoNanosNow
    -- subterms: this node's walks plus the transparent / shared-auxiliary walks it triggered first
    let subterms := tyVisits + vVisits + ((← get).transVisits - tv0)
    let stat : DeclStat := { name := n, ns := t1 - t0, subterms, capped }
    slow := pushTop slow stat (·.ns)
    large := pushTop large stat (·.subterms)
  writeNs := writeNs + (← oN.close) + (← oE.close)
  let tEnd ← IO.monoNanosNow
  let st ← get

  -- 5. summary.json (deterministic compatibility copy) and unit.json (written last)
  let level := levelStr cfg.level
  -- value-less theorems only matter when value edges are wanted
  let sanityChecked := !cfg.typeOnly
  let sanityOk : Bool := !sanityChecked || nAxioms ≤ cfg.maxAxioms
  let counts := Json.mkObj [
    ("modules", nMods), ("constants", nTotal), ("nodes", nodes.size), ("transparent", nTransparent),
    ("edges", nEdges), ("axioms", nAxioms),
    ("roles", Json.mkObj (Role.all.toList.map fun r => (r.str, toJson (roleCounts.getD r.str 0)))),
    ("edges_side", Json.mkObj [("type", sideCounts[1]!), ("value", sideCounts[2]!), ("both", sideCounts[3]!)]),
    ("edges_pos", Json.mkObj [("explicit", posCounts[0]!), ("implicit", posCounts[1]!),
                              ("inst_implicit", posCounts[2]!), ("other", posCounts[3]!)]),
    ("capped_nodes", nCapped), ("capped_transparent", st.taintedTrans.size),
    ("uses_sorry", nSorry), ("struct_parents", nParents), ("modules_with_title", nTitled),
    ("fold_cycles", st.cycles), ("dangling", st.dangling), ("tsv_escaped", nEscaped),
    ("repeated_const_entries", nDup)]
  let summary := Json.mkObj [
    ("lean_version", Lean.versionString), ("roots", toJson cfg.roots), ("olean_level", level),
    ("modules", nMods), ("constants", nTotal), ("transparent", nTransparent),
    ("nodes", nodes.size), ("edges", nEdges), ("axioms", nAxioms)]
  let t2 ← IO.monoNanosNow
  IO.FS.writeFile (cfg.outDir / "summary.json") (summary.pretty ++ "\n")
  let extractMs := (tEnd - tStart - writeNs) / 1000000
  let writeMs := (writeNs + (← IO.monoNanosNow) - t2) / 1000000
  let peak ← procStatusKB "VmHWM"
  let unit := Json.mkObj <| [
    ("schema", Json.str "atlas-raw/1")] ++ cfg.unitMeta ++ [
    ("toolchain", Json.str Lean.versionString),
    ("roots", toJson cfg.roots), ("olean_level", level),
    ("edges_mode", if cfg.typeOnly then "type" else "all"),
    ("subterm_cap", cfg.cap), ("max_depth", cfg.maxDepth),
    ("counts", counts),
    ("timing_ms", Json.mkObj [("import", cfg.importMs), ("extract", extractMs), ("write", writeMs)]),
    ("peak_rss_mb", match peak with | some kb => toJson (kb / 1024) | none => Json.null),
    ("memo", Json.mkObj [("fold", st.foldMemo.size), ("node_ids", st.nodeId.size),
                         ("trans", st.transMemo.size), ("trans_entries", st.transEntries),
                         ("node_expansions", nodeVisits), ("trans_expansions", st.transVisits)]),
    ("sanity", Json.mkObj [("n_value_less_theorems", nAxioms), ("threshold", cfg.maxAxioms),
                           ("checked", sanityChecked), ("ok", sanityOk)]),
    ("slowest", Json.mkObj [("by_ms", topJson slow (·.ns)), ("by_subterms", topJson large (·.subterms))])]
  -- written last, atomically: its presence means every other file is complete
  IO.FS.writeFile (cfg.outDir / "unit.json.tmp") (unit.pretty ++ "\n")
  IO.FS.rename (cfg.outDir / "unit.json.tmp") (cfg.outDir / "unit.json")
  IO.println s!"modules={nMods} constants={nTotal} transparent={nTransparent} nodes={nodes.size} edges={nEdges} axioms={nAxioms} import_ms={cfg.importMs} extract_ms={extractMs} write_ms={writeMs} capped={nCapped} aliases={roleCounts.getD "alias" 0}"
  if !sanityOk then
    IO.eprintln s!"[atlas-extract] SANITY CHECK FAILED: {nAxioms} value-less theorems/axioms > {cfg.maxAxioms}: proof bodies did not load (ATLAS_LEVEL={level}). Outputs were written; exiting 3."
    return 3
  return 0

end AtlasExtract

open AtlasExtract in
/-- Read `lake-manifest.json` packages as `[{name, url, rev}]`. -/
def readDeps : IO (Except String Json) := do
  let path? ← match ← IO.getEnv "ATLAS_MANIFEST" with
    | some p => pure (some (System.FilePath.mk p))
    | none => do
      let p := System.FilePath.mk "lake-manifest.json"
      pure (if ← p.pathExists then some p else none)
  let some path := path? | return .ok (Json.arr #[])
  let txt ← try IO.FS.readFile path catch e => return .error s!"cannot read {path}: {e}"
  match Json.parse txt with
  | .error e => return .error s!"cannot parse {path}: {e}"
  | .ok j =>
    let pkgs := (j.getObjValD "packages").getArr?.toOption.getD #[]
    let field (p : Json) (k : String) : Json := match p.getObjValD k with
      | .str s => .str s
      | _ => .null
    return .ok <| Json.arr <| pkgs.map fun p =>
      Json.mkObj [("name", field p "name"), ("url", field p "url"), ("rev", field p "rev")]

def envNat (k : String) (d : Nat) : IO (Except String Nat) := do
  match ← IO.getEnv k with
  | none => return .ok d
  | some s => match s.toNat? with
    | some n => return .ok n
    | none => return .error s!"{k}={s} is not a natural number"

def containsStr (s pat : String) : Bool := (s.splitOn pat).length > 1

open AtlasExtract in
unsafe def main (args : List String) : IO UInt32 := do
  let outDir :: mods@(_ :: _) := args
    | IO.eprintln "usage: atlas-extract OUT_DIR MODULE [MODULE ...]"; return 1
  let fail (msg : String) : IO UInt32 := do IO.eprintln s!"atlas-extract: {msg}"; return 2
  -- `.private` (the default) loads proof bodies from `.olean.private`; with `.exported` (or
  -- `.server`), theorems of module-system files look like axioms (no value) and value edges vanish.
  let level ← match ← IO.getEnv "ATLAS_LEVEL" with
    | none | some "private" => pure OLeanLevel.private
    | some "server" => pure .server
    | some "exported" => pure .exported
    | some v => return ← fail s!"ATLAS_LEVEL={v}: expected 'private', 'server' or 'exported'"
  let typeOnly ← match ← IO.getEnv "ATLAS_EDGES" with
    | none | some "all" => pure false
    | some "type" => pure true
    | some v => return ← fail s!"ATLAS_EDGES={v}: expected 'type' or 'all'"
  let .ok cap ← envNat "ATLAS_SUBTERM_CAP" 1000000 | return ← fail "bad ATLAS_SUBTERM_CAP"
  let .ok maxDepth ← envNat "ATLAS_MAX_DEPTH" 10000 | return ← fail "bad ATLAS_MAX_DEPTH"
  let .ok maxAxioms ← envNat "ATLAS_MAX_AXIOMS" 1000 | return ← fail "bad ATLAS_MAX_AXIOMS"
  let .ok every ← envNat "ATLAS_PROGRESS_EVERY" 500 | return ← fail "bad ATLAS_PROGRESS_EVERY"
  let deps ← match ← readDeps with
    | .ok d => pure d
    | .error e => return ← fail e
  let envStr (k : String) : IO Json := do return jnull? (← IO.getEnv k)
  let unitMeta : List (String × Json) := [
    ("package", ← envStr "ATLAS_PACKAGE"), ("repo", ← envStr "ATLAS_REPO"),
    ("rev", ← envStr "ATLAS_REV"), ("tag", ← envStr "ATLAS_TAG"),
    ("extractor_sha", ← envStr "ATLAS_EXTRACTOR_SHA"), ("deps", deps)]
  let runtimeFail (msg : String) : IO UInt32 := do
    IO.eprintln s!"atlas-extract: {msg}"
    IO.eprintln "[atlas-extract] FAILED: outputs are incomplete (no unit.json); exiting 4."
    return 4
  -- a previous run's completion marker must not survive a failed re-run into the same directory
  let r ← (do
    for f in ["unit.json", "unit.json.tmp", "summary.json"] do
      let p := System.FilePath.mk outDir / f
      if ← p.pathExists then IO.FS.removeFile p : IO Unit).toBaseIO
  if let .error e := r then return ← runtimeFail s!"cannot clear {outDir}: {e}"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let t0 ← IO.monoMsNow
  let env ← match ← (importModules (mods.toArray.map fun m => { module := m.toName }) {}
      (loadExts := true) (level := level)).toBaseIO with
    | .ok env => pure env
    | .error e =>
      let msg := toString e
      -- [toolchain-sensitive] Lean 4.36 reads `.olean.server` and `.olean.private` of every
      -- module-system file whatever the level (Environment.lean, readModuleDataPartsOfMod)
      if containsStr msg ".olean.private" || containsStr msg ".olean.server" then
        IO.eprintln s!"atlas-extract: import failed: {msg}"
        IO.eprintln "[atlas-extract] PROOF BODIES MISSING: .olean.private/.olean.server files are absent (cache without private oleans?). Lean cannot import module-system files without them at any ATLAS_LEVEL, so ATLAS_EDGES=type does not help; rebuild or re-fetch the oleans. Nothing was written; exiting 3."
        return 3
      return ← runtimeFail s!"import failed: {msg}"
  let t1 ← IO.monoMsNow
  IO.eprintln s!"[atlas-extract] imported {env.header.moduleNames.size} modules in {t1 - t0} ms"
  let cfg : AtlasExtract.Config := {
    outDir, roots := mods.toArray, level, typeOnly, cap, maxDepth, maxAxioms, every,
    importMs := t1 - t0, unitMeta }
  let ctx : Core.Context := { fileName := "<atlas-extract>", fileMap := default, maxHeartbeats := 0 }
  match ← (((AtlasExtract.run cfg).run' {}).toIO ctx { env }).toBaseIO with
  | .ok (code, _) => return code
  | .error e => runtimeFail (toString e)
