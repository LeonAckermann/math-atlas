import Lean

/- Constant-level dependency dump that mirrors `#print axioms` (Lean.CollectAxioms) exactly:
axiom: itself; def/thm/opaque: type + value; ctor/rec: type; inductive: type + its constructors; quot: nothing.
Writes consts.tsv (i, name, kind, module, unsafe, human), cedges.tsv (src, dst, side: 1 type, 2 value, 3 both), modules.txt. -/
open Lean

def kindStr : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def deps : ConstantInfo → Array Name × Array Name
  | .defnInfo v => (v.type.getUsedConstants, v.value.getUsedConstants)
  | .thmInfo v => (v.type.getUsedConstants, v.value.getUsedConstants)
  | .opaqueInfo v => (v.type.getUsedConstants, v.value.getUsedConstants)
  | .ctorInfo v => (v.type.getUsedConstants, #[])
  | .recInfo v => (v.type.getUsedConstants, #[])
  | .inductInfo v => (v.type.getUsedConstants ++ v.ctors.toArray, #[])
  | _ => (#[], #[])

/-- Written by a person: not a recursor, matcher, `_proof_N`/`eq_N`/`match_N` helper, `noConfusion`,
    structure projection or deprecated alias. -/
def isHuman (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .inductInfo _ | .axiomInfo _) &&
  !(privateToUserName n).isInternalDetail && !isAuxRecursor env n && !isNoConfusion env n &&
  !Meta.isMatcherCore env n &&
  (env.getProjectionFnInfo? n).isNone &&            -- structure fields (e.g. `And.left`) belong to the structure
  !((Linter.deprecatedAttr.getParam? env n).isSome && ((ci.value?.map (·.consumeMData.isConst)).getD false))
                                                    -- `@[deprecated] alias`: a second name for its target

unsafe def main (args : List String) : IO UInt32 := do
  let outDir :: mods@(_ :: _) := args | IO.eprintln "usage: constdump OUT MODULE..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
    (loadExts := true) (level := .private)
  IO.FS.createDirAll outDir
  let mut idx : Std.HashMap Name Nat := {}
  let mut order : Array (Name × Nat) := #[]
  for mi in [0:env.header.moduleData.size] do
    for n in env.header.moduleData[mi]!.constNames do
      if !idx.contains n then
        idx := idx.insert n order.size
        order := order.push (n, mi)
  let hc ← IO.FS.Handle.mk (outDir / "consts.tsv") .write
  let he ← IO.FS.Handle.mk (outDir / "cedges.tsv") .write
  let mut bufC := ""
  let mut bufE := ""
  let mut nE := 0
  for i in [0:order.size] do
    let (n, mi) := order[i]!
    let some ci := env.find? n | continue
    bufC := bufC ++ s!"{i}\t{n.toString (escape := false)}\t{kindStr ci}\t{mi}\t{if ci.isUnsafe then 1 else 0}\t{if isHuman env n ci then 1 else 0}\n"
    let (ty, va) := deps ci
    let mut m : Std.HashMap Nat Nat := {}
    for d in ty do
      if let some j := idx[d]? then
        if j != i then m := m.insert j (m.getD j 0 ||| 1)
    for d in va do
      if let some j := idx[d]? then
        if j != i then m := m.insert j (m.getD j 0 ||| 2)
    for (j, s) in m.toArray.qsort (fun a b => a.1 < b.1) do
      bufE := bufE ++ s!"{i}\t{j}\t{s}\n"
      nE := nE + 1
    if bufE.utf8ByteSize > 4000000 then he.putStr bufE; bufE := ""
    if bufC.utf8ByteSize > 4000000 then hc.putStr bufC; bufC := ""
  hc.putStr bufC; he.putStr bufE
  let hm ← IO.FS.Handle.mk (outDir / "modules.txt") .write
  for mn in env.header.moduleNames do hm.putStrLn mn.toString
  IO.println s!"constants={order.size} edges={nE}"
  return 0
