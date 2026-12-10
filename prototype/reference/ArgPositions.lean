import Lean
open Lean Meta

/-- binder infos of the leading foralls of a type (syntactic walk) -/
partial def binderInfos (t : Expr) (acc : Array BinderInfo := #[]) : Array BinderInfo :=
  match t with
  | .forallE _ _ b bi => binderInfos b (acc.push bi)
  | .mdata _ b => binderInfos b acc
  | _ => acc

abbrev CM := StateM (Std.HashMap Name Nat × Std.HashSet (Expr × Nat))

def upd (c : Name) (k : Nat) : CM Unit :=
  modify fun (m, v) => match m.get? c with
    | some k' => (if k < k' then m.insert c k else m, v)
    | none => (m.insert c k, v)

/-- collect constants with the "strongest" position class seen:
  0 = explicit position, 1 = implicit position, 2 = inst-implicit position.
  Memoized on (subterm, class) so shared DAG subterms are visited once. -/
partial def collect (env : Environment) (e : Expr) (cls : Nat) : CM Unit := do
  if (← get).2.contains (e, cls) then return
  modify fun (m, v) => (m, v.insert (e, cls))
  match e with
  | .const c _ => upd c cls
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let mut bis : Array BinderInfo := #[]
    match fn with
    | .const c _ =>
      upd c cls
      bis := match env.find? c with
        | some ci => binderInfos ci.type
        | none => #[]
    | _ => collect env fn cls
    for i in [0:args.size] do
      let bi := bis[i]?.getD .default
      let k := if bi.isInstImplicit then max cls 2
               else if bi.isImplicit || bi.isStrictImplicit then max cls 1
               else cls
      collect env args[i]! k
  | .lam _ t b _ => do collect env t (max cls 1); collect env b cls
  | .forallE _ t b _ => do collect env t cls; collect env b cls
  | .letE _ t v b _ => do collect env t (max cls 1); collect env v cls; collect env b cls
  | .mdata _ b => collect env b cls
  | .proj s _ b => do upd s 1; collect env b cls
  | _ => pure ()

def runCollect (env : Environment) (es : List Expr) : Std.HashMap Name Nat :=
  let act : CM Unit := es.forM fun e => collect env e 0
  (act.run ({}, {})).2.1

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"

def depsJson (m : Std.HashMap Name Nat) (self : Name) : Json :=
  Json.arr <| (m.toArray.filter (·.1 != self)).map fun (n, k) => Json.arr #[toJson n.toString, toJson k]

unsafe def main (args : List String) : IO Unit := do
  let out := args.headD "decls.jsonl"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Init}, {module := `Std}, {module := `Lean}] {} (trustLevel := 1024) (loadExts := true)
  let h ← IO.FS.Handle.mk out .write
  let simpState := simpExtension.getState env
  let mut n := 0
  for (name, ci) in env.constants.map₁.toList do
    let modName := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!.toString
      | none => ""
    let tyDeps := runCollect env [ci.type]
    let valDeps : Std.HashMap Name Nat := match ci with
      | .defnInfo v => runCollect env [v.value]
      | .thmInfo v => runCollect env [v.value]
      | .opaqueInfo v => runCollect env [v.value]
      | .inductInfo v => runCollect env (v.ctors.filterMap fun c => (env.find? c).map (·.type))
      | _ => {}
    let doc ← findDocString? env name
    let j := Json.mkObj [
      ("n", toJson name.toString), ("k", toJson (kindOf ci)), ("m", toJson modName),
      ("inst", toJson (isInstanceCore env name)), ("cls", toJson (isClass env name)),
      ("struct", toJson (isStructure env name)),
      ("internal", toJson (name.isInternalDetail || isAuxRecursor env name || isNoConfusion env name || Lean.Meta.isMatcherCore env name)),
      ("simp", toJson (simpState.lemmaNames.contains (.decl name))),
      ("doc", toJson doc.isSome),
      ("proj", toJson (env.getProjectionFnInfo? name).isSome),
      ("tyLen", toJson ci.type.approxDepth.toNat),
      ("t", depsJson tyDeps name), ("v", depsJson valDeps name)]
    h.putStrLn j.compress
    n := n + 1
  IO.println s!"wrote {n} constants"
