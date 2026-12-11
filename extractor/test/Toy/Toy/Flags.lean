import Toy.Fold
/-! Flags, deprecation, sorry, and edge side/position cases for atlas-extract.

This module doc has no Markdown heading, so `doc_title` falls back to its first sentence.
It is a classic (non-`module`) file, unlike Toy.Fold and Toy.Basic. Case ids refer to
extractor/test/check_toy.py. -/
-- [C26] doc_title: first-sentence fallback. [C27] a non-module file importing a module.

namespace Flags

-- [C21] simp: a `@[simp]` theorem, a theorem made simp later by `attribute [simp]`, and a
-- `@[simp] def` (only its equation lemma enters the simp set, so the def's `fl.simp` is false).
@[simp] theorem double_eq (n : Nat) : n + n = 2 * n := by omega
theorem add_zero' (n : Nat) : n + 0 = n := rfl
attribute [simp] add_zero'
@[simp] def simpDef (n : Nat) : Nat := n + 1

-- [C18] Deprecated aliases fold into their target (role `alias`). [C19] non-deprecated aliases
-- do not. [C20] `dep` of deprecated nodes. (The build warns about changed types; intended.)
def newName (n : Nat) : Nat := n + 1
theorem newName_pos (n : Nat) : 0 < newName n := Nat.succ_pos n

-- [C18] eta-expanded deprecated alias
@[deprecated newName (since := "2026-01-01")] def oldName (n : Nat) : Nat := newName n
-- [C18] bare deprecated alias
@[deprecated newName (since := "2026-01-02")] def oldName2 := newName
-- [C18] deprecated alias of a deprecated alias: folded into the final target `newName`
set_option linter.deprecated false in
@[deprecated oldName (since := "2026-01-03")] def olderName := oldName
-- [C18] deprecated theorem alias
@[deprecated newName_pos (since := "2026-01-04")] theorem oldName_pos : ∀ n, 0 < newName n :=
  newName_pos
-- [C18] universe-specialised alias `@t.{1}`
def myId.{u} {α : Sort u} (a : α) : α := a
@[deprecated myId (since := "2026-01-06")] def myId1 := @myId.{1}
-- [C18] deprecated alias of a constructor: folds into the structure (the constructor's node)
@[deprecated Fold.P2.mk (since := "2026-01-07")] def mkP2 := @Fold.P2.mk
-- [C19] non-deprecated alias: NOT folded
theorem newName_pos_alias : ∀ n, 0 < newName n := newName_pos
-- [C20] deprecated specialisation (not an alias): a node with `dep.to` and `dep.since`
@[deprecated newName_pos (since := "2026-01-05")] theorem newName_zero_pos : 0 < newName 0 :=
  newName_pos 0
-- [C20] deprecated without a replacement: `dep.to` null
@[deprecated "no replacement" (since := "2025-06-01")] def gone : Nat := 0

-- [C22] `sorry` (the build warns; intended). `uses_sorry` is direct only: a theorem that merely
-- uses a sorried theorem is not flagged. A sorry in a proof abstracted into a folded `_proof_`
-- member counts for the definition it is folded into.
theorem sorried : 1 = 1 := sorry
theorem uses_sorried : 1 = 1 := sorried
def sorryProof (n : Nat) : Fin (n + 1) := ⟨0, sorry⟩
def sorryInAux (n : Nat) : Fin (n + 1) := ⟨0, Nat.lt_of_lt_of_le sorry (Nat.le_refl _)⟩

-- [C23] Argument positions. `usesImplicit` passes `Marker` only as an implicit argument
-- (pos 1); `3 : Nat` elaborates to `@OfNat.ofNat Nat 3 (instOfNatNat 3)` (pos 2 for the
-- instance). `usesInst` passes `instHasMMarker` as an instance-implicit argument (pos 2) and
-- `Marker` explicitly (pos 0). Head constants are explicit (pos 0).
structure Marker where
class HasM (α : Type) where
  m : Nat
instance instHasMMarker : HasM Marker := ⟨7⟩
set_option linter.unusedVariables false in
def constFn {α : Type} (a : Nat) : Nat := a
def getM (α : Type) [HasM α] : Nat := HasM.m α
def usesImplicit : Nat := constFn (α := Marker) 3
def usesInst : Nat := getM Marker

-- [C24] Edge sides. `typeOnly`'s statement mentions `Phantom`, its value does not (side 1); its
-- value mentions `Unit.unit`, its statement does not (side 2); `usesImplicit` mentions `Nat` in
-- both (side 3).
def Phantom : Type := Unit
def typeOnly : Phantom := ()

-- [C25] has_doc; the range starts at the docstring, sel at the name (check_toy.py pins these lines).
/-- documented -/
def documented : Nat := 1
def undocumented : Nat := 2

-- [C37] Lean caches matchers, abstracted proofs and simp-preprocessed lemmas by type and reuses
-- them across the declarations of a module: `f2` uses `f1.match_1`, `g2` uses `g1._proof_2`, and
-- `u2`'s proof uses `u1._simp_1` (`le_newName` preprocessed for simp). v1: another declaration's
-- matcher maps to no node and its `_proof_`/`_simp_` pass through, so there is no false edge to
-- `f1`, `g1` or `u1`, and `g2`/`u2` get the real dependencies (the omega lemmas, `le_newName`).
-- (Theorems `t1`/`t2` with the same `simp [le_newName]` each make their own `_simp_` lemma.)
def f1 (n : Nat) : Bool := match n with | 0 => true | _ => false
def f2 (n : Nat) : Bool := match n with | 0 => true | _ => false
def g1 (n : Nat) : Fin (n + 1) := ⟨0, by omega⟩
def g2 (n : Nat) : Fin (n + 1) := ⟨0, by omega⟩
theorem le_newName (n : Nat) : n ≤ newName n := Nat.le_succ n
theorem t1 (n : Nat) : n ≤ newName n + 0 := by simp [le_newName]
theorem t2 (n : Nat) : n ≤ newName n + 0 := by simp [le_newName]
def u1 (n : Nat) : {m : Nat // n ≤ m} := ⟨newName n, by simp [le_newName]⟩
def u2 (n : Nat) : {m : Nat // n ≤ m ∧ True} := ⟨newName n, by simp [le_newName]⟩

-- [C41] simp in the reverse direction (`@[simp ←]` is a separate simp entry, stored as
-- `newName_eq._simp_1`) and as a pre-lemma.
@[simp ←] theorem newName_eq (n : Nat) : n + 1 = newName n := rfl
@[simp↓] theorem newName_zero : newName 0 = 1 := rfl
-- [C37] (continued) A `_simp_` lemma whose value uses its own prefix (`Nat.add_left_cancel_iff._simp_1`,
-- the simp form of the core iff `Nat.add_left_cancel_iff`) stands for that declaration: the proof
-- below depends on `Nat.add_left_cancel_iff`, not on the `propext` inside the `_simp_` lemma.
theorem newName_add_use (n : Nat) : newName (n + 1) = newName n + 1 := by simp

-- [C42] `scoped` instances and simp lemmas are inactive in the imported environment; v1 reads the
-- scoped entries: kind instance / fl.instance, fl.simp.
scoped instance instHasMPhantom : HasM Phantom := ⟨1⟩
def plainHasM : HasM Unit := ⟨2⟩
attribute [scoped instance] plainHasM
@[scoped simp] theorem newName_one : newName 1 = 2 := rfl
theorem newName_two : newName 2 = 3 := rfl
attribute [scoped simp] newName_two

-- [C43] An equation lemma of a Toy.Fold definition realized here, in a later module: it folds into
-- `Fold.isZero` (members m = Toy.Flags) but contributes no dependencies to it (v1: members of
-- another module never do; their dependencies can lie outside the node module's imports).
theorem isZero_zero : Fold.isZero 0 = true := by rw [Fold.isZero.eq_def]; rfl

-- [C32] A real theorem whose name merely starts with `proof_`. Known issue K6: the `proof_`
-- prefix heuristic makes it an auxiliary without an existing parent, i.e. transparent.
theorem proof_irrel_toy (p : Prop) (h₁ h₂ : p) : h₁ = h₂ := rfl

end Flags
