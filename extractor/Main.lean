/-
atlas-extract: dump a declaration-level dependency graph of a Lean 4 environment as JSONL.

Usage:  atlas-extract OUT_DIR MOD1 [MOD2 ...]
  e.g.  atlas-extract out Init Std Lean          (or: atlas-extract out Mathlib)

Writes OUT_DIR/nodes.jsonl, OUT_DIR/edges.jsonl, OUT_DIR/modules.jsonl, OUT_DIR/members.tsv,
OUT_DIR/transparent.txt and OUT_DIR/summary.json (counts, timings, axiom sanity count).
Set ATLAS_LEVEL=exported to load only the public olean data (for diagnostics; proof edges vanish).
Auto-generated declarations (recursors, casesOn, noConfusion, match_/proof_/eq_ lemmas,
_simp/_auxLemma, private-name wrappers, macro-scoped names, structure projections, constructors)
are collapsed into their human-written parent, or made "transparent" if they have no parent.
-/
import Lean
open Lean Meta

namespace AtlasExtract

/-- Mechanically generated companions of an inductive type. Their own dependencies are noise
(PProd, PUnit, Nat.rec, ...), so we merge them into the inductive and ignore their deps. -/
def isInductiveCompanion (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  match ci with
  | .recInfo _ | .ctorInfo _ => true
  | _ =>
    isAuxRecursor env n || isNoConfusion env n || isMatcherCore env n ||
    match n with
    | .str p s =>
      match env.find? p with
      | some (.inductInfo _) =>
        ["ndrec", "ndrecOn", "noConfusionType", "ofNat", "toCtorIdx", "ctorIdx", "ctorElim",
         "ctorElimType", "below", "ibelow", "brecOn", "binductionOn", "sizeOf_spec"].contains s
        || s.startsWith "brecOn_" || s.startsWith "below_" || s.startsWith "rec_"
        || s.startsWith "_sizeOf"
      | some (.ctorInfo _) => ["injEq", "inj", "sizeOf_spec", "elim", "noConfusion"].contains s
      | _ => false
    | _ => false

/-- Auto-generated *detail* of some other declaration (to be merged into a prefix of its name). -/
def isAuxName (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  n.hasMacroScopes || u.isInternalDetail || isReservedName env n ||
  match u with
  | .str _ s => s.startsWith "proof_" || s.startsWith "match_" || s.startsWith "unsafe_"
               || s.startsWith "grind_" || s == "_unary" || s == "_binary"
  | _ => false

/-- Walk up the name hierarchy to the nearest existing constant. -/
partial def nearestExistingPrefix (env : Environment) (n : Name) : Option Name :=
  match n.getPrefix with
  | .anonymous => none
  | p => if isPrivatePrefix p then none
         else if env.contains p then some p else nearestExistingPrefix env p

/-- The human-written node a constant is merged into (`none` = transparent / no node). -/
partial def representative (env : Environment) (n : Name) : Option Name :=
  match env.find? n with
  | none => none
  | some ci =>
    match ci with
    | .ctorInfo v => representative env v.induct
    | .recInfo _ => (nearestExistingPrefix env n).bind (representative env)
    | _ =>
      if let some info := env.getProjectionFnInfo? n then
        match env.find? info.ctorName with
        | some (.ctorInfo cv) => representative env cv.induct
        | _ => some n
      else if isInductiveCompanion env n ci || isAuxName env n then
        (nearestExistingPrefix env n).bind (representative env)
      else some n

def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  if isInstanceCore env n then "instance" else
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

def rangeJson (r : DeclarationRange) : Json :=
  Json.arr #[r.pos.line, r.pos.column, r.endPos.line, r.endPos.column]

structure St where
  repMemo   : Std.HashMap Name (Option Name) := {}
  /-- for transparent constants: the representatives they (transitively) stand for -/
  transMemo : Std.HashMap Name NameSet := {}

abbrev M := StateT St CoreM

partial def rep (n : Name) : M (Option Name) := do
  if let some r := (← get).repMemo[n]? then return r
  let env ← getEnv
  let mut r := representative env n
  -- Declarations generated *by* another declaration's command (deriving handlers, `where`-less
  -- instance helpers, Mathlib's `simps`/`reassoc`/... when nested under the source name) share the
  -- source's declaration range; merge them into that name-prefix parent.
  if r == some n then
    if let some p := nearestExistingPrefix env n then
      if let some rn ← findDeclarationRanges? n then
        if let some rp ← findDeclarationRanges? p then
          if rn.range == rp.range then r ← rep p
  modify fun s => { s with repMemo := s.repMemo.insert n r }
  return r

/-- Representatives reached from constant `d`: itself if it has one, else (transparently)
those of the constants it uses. `visiting` breaks cycles. -/
partial def targets (d : Name) (visiting : NameSet := {}) : M NameSet := do
  if let some r ← rep d then return ({} : NameSet).insert r
  if let some s := (← get).transMemo[d]? then return s
  if visiting.contains d then return {}
  let some ci := (← getEnv).find? d | return {}
  let mut acc : NameSet := {}
  let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  for u in used do
    if u != d then
      for t in (← targets u (visiting.insert d)) do acc := acc.insert t
  modify fun s => { s with transMemo := s.transMemo.insert d acc }
  return acc

/-- Counts reported by `run` (written to `summary.json` by `main`). -/
structure Counts where
  constants   : Nat := 0
  transparent : Nat := 0
  nodes       : Nat := 0
  edges       : Nat := 0
  /-- `axiomInfo` constants. With `.private` oleans this is only the handful of real axioms; if
  proof bodies failed to load, module-system theorems show up as axioms and this explodes. -/
  axioms      : Nat := 0

def run (outDir : System.FilePath) : M Counts := do
  let env ← getEnv
  IO.FS.createDirAll outDir
  let hN ← IO.FS.Handle.mk (outDir / "nodes.jsonl") .write
  let hE ← IO.FS.Handle.mk (outDir / "edges.jsonl") .write
  let hM ← IO.FS.Handle.mk (outDir / "modules.jsonl") .write
  let hT ← IO.FS.Handle.mk (outDir / "transparent.txt") .write  -- debug: constants with no node
  -- every constant: kernel name (incl. `_private.` prefix) TAB representative (empty = transparent)
  -- TAB defining module TAB flags ("unsafe" or empty); used to reconcile against Mathlib's
  -- `api.jsonl` by exact name set
  let hMem ← IO.FS.Handle.mk (outDir / "members.tsv") .write
  let simpLemmas := (simpExtension.getState env).lemmaNames
  -- 1. module import graph
  for i in [0:env.header.moduleNames.size] do
    let md := env.header.moduleData[i]!
    hM.putStrLn (Json.compress <| json% {
      module: $(env.header.moduleNames[i]!), imports: $((md.imports.map (·.module)).toList.eraseDups.toArray),
      n_constants: $(md.constNames.size) })
  -- 2. gather member constants per representative, in module order
  let mut members : Std.HashMap Name (Array Name) := {}
  let mut order : Array (Name × Nat) := #[]   -- (representative, module idx)
  let mut nTotal := 0
  let mut nTransparent := 0
  let mut nAxioms := 0
  for i in [0:env.header.moduleNames.size] do
    for n in env.header.moduleData[i]!.constNames do
      nTotal := nTotal + 1
      let ci? := env.find? n
      if ci? matches some (.axiomInfo _) then nAxioms := nAxioms + 1
      let modName := env.header.moduleNames[i]!
      -- 4th column: "unsafe" for unsafe constants (Mathlib's api.jsonl excludes them)
      let flag := if ci?.any (·.isUnsafe) then "unsafe" else ""
      match ← rep n with
      | none =>
        nTransparent := nTransparent + 1; hT.putStrLn n.toString
        hMem.putStrLn s!"{n}\t\t{modName}\t{flag}"
      | some r =>
        hMem.putStrLn s!"{n}\t{r}\t{modName}\t{flag}"
        if r == n then order := order.push (n, i)
        members := members.alter r fun | none => some #[n] | some a => some (a.push n)
  -- 3. nodes + edges
  let mut nEdges := 0
  for (n, modIdx) in order do
    let some ci := env.find? n | continue
    let ranges ← findDeclarationRanges? n
    let doc? ← findInternalDocString? env n
    let mut node : Json := json% {
      name: $(privateToUserName n), kind: $(kindOf env n ci),
      module: $(env.header.moduleNames[modIdx]!), has_doc: $(doc?.isSome),
      range: $(ranges.map (rangeJson ·.range)) }
    let mut extra : List (String × Json) := []
    if isPrivateName n then extra := ("private", true) :: extra
    if simpLemmas.contains (.decl n) then extra := ("simp", true) :: extra
    if isMarkedMeta env n then extra := ("meta", true) :: extra
    if let some e := Linter.deprecatedAttr.getParam? env n then
      extra := ("deprecated", e.newName?.map toString |>.getD "") :: extra
    let ms := (members.getD n #[]).size
    if ms > 1 then extra := ("n_members", ms) :: extra
    for (k, v) in extra do node := node.setObjVal! k v
    hN.putStrLn node.compress
    -- statement-level deps: own type. value-level deps: own value + bodies of merged aux decls.
    let mut tyDeps : NameSet := {}
    let mut valDeps : NameSet := {}
    for u in ci.type.getUsedConstants do
      for t in (← targets u) do tyDeps := tyDeps.insert t
    for m in members.getD n #[] do
      let some mci := env.find? m | continue
      let isCompanion := m != n && isInductiveCompanion env m mci && !(mci matches .ctorInfo _)
      if isCompanion || env.isProjectionFn m then continue
      let mut used := (mci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
      if m != n then used := used ++ mci.type.getUsedConstants  -- ctor field types, aux lemma stmts
      for u in used do
        for t in (← targets u) do valDeps := valDeps.insert t
    let src := toString (privateToUserName n)
    for t in tyDeps do
      if t != n then
        hE.putStrLn (Json.compress <| json% {src: $src, dst: $(toString (privateToUserName t)), kind: "type"})
        nEdges := nEdges + 1
    for t in valDeps do
      if t != n && !tyDeps.contains t then
        hE.putStrLn (Json.compress <| json% {src: $src, dst: $(toString (privateToUserName t)), kind: "value"})
        nEdges := nEdges + 1
  return { constants := nTotal, transparent := nTransparent, nodes := order.size, edges := nEdges,
           axioms := nAxioms }

end AtlasExtract

open AtlasExtract in
unsafe def main (args : List String) : IO UInt32 := do
  let outDir :: mods@(_ :: _) := args
    | IO.eprintln "usage: atlas-extract OUT_DIR MODULE [MODULE ...]"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let t0 ← IO.monoMsNow
  -- `.private` (the default) loads proof bodies from `.olean.private`; with `.exported`, theorems of
  -- module-system files look like axioms (no value) and value-level edges vanish.
  let level := if (← IO.getEnv "ATLAS_LEVEL") == some "exported" then OLeanLevel.exported else .private
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
    (loadExts := true) (level := level)
  let t1 ← IO.monoMsNow
  let ctx : Core.Context := { fileName := "<atlas-extract>", fileMap := default, maxHeartbeats := 0 }
  let (c, _) ← ((AtlasExtract.run outDir).run' {}).toIO ctx { env }
  let t2 ← IO.monoMsNow
  let nMods := env.header.moduleNames.size
  IO.println s!"modules={nMods} constants={c.constants} transparent={c.transparent} nodes={c.nodes} edges={c.edges} axioms={c.axioms} import_ms={t1-t0} extract_ms={t2-t1}"
  IO.FS.writeFile (System.FilePath.mk outDir / "summary.json") <| (json% {
    lean_version: $(Lean.versionString), roots: $(mods.toArray),
    olean_level: $(if level == .private then "private" else "exported"),
    modules: $nMods, constants: $(c.constants), transparent: $(c.transparent),
    nodes: $(c.nodes), edges: $(c.edges), axioms: $(c.axioms),
    import_ms: $(t1-t0), extract_ms: $(t2-t1) }).pretty ++ "\n"
  return 0
