module
/-!
# Fold cases: structures, classes and inductives ##

Golden test input for atlas-extract, checked by `extractor/test/check_toy.py`. Every declaration
below exercises one folding rule (members.tsv role/rule) or one node flag; the case ids in the
comments (`[C01]`, ...) are the ones check_toy.py reports. This is a module-system file.
-/
-- [C26] doc_title: the first ATX heading, trailing `#`s stripped.
@[expose] public section

namespace Fold

-- [C01] Structure: the constructor folds as `ctor`, projections as `projection`/`proj`, the
-- recursor as `companion`/`rec`, casesOn/noConfusion/injEq/sizeOf/... as `companion:*`, the
-- default value `P2.y._default` as `aux:_default`. [C25] has a docstring.
/-- A point in the plane. -/
structure P2 where
  x : Nat
  y : Nat := 0

-- [C02] `extends`: `parents` = [P2]; `toP2` is a projection; the inherited default gets
-- `P3.y._inherited_default`.
structure P3 extends P2 where
  z : Nat

-- [C03] Diamond: `D extends B, C` where both extend `A`, so `C` is a non-subobject parent: `D.toC`
-- is a generated definition (folded by prefix-range), not a projection. `parents` lists both.
structure A where
  a : Nat
structure B extends A where
  b : Nat
structure C extends A where
  c : Nat
structure D extends B, C

-- [C04] Class, class `extends` (parents), and a named data instance.
class Op (α : Type) where
  op : α → α → α
class Op2 (α : Type) extends Op α where
  op2 : α → α
instance instOpP2 : Op P2 := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩

-- [C05] Prop-valued class: its instance compiles to a theorem, so `prop_instance`.
class IsGood (n : Nat) : Prop where
  good : n = n
instance isGoodZero : IsGood 0 := ⟨rfl⟩

-- [C06] Inductive type: rec, recOn, casesOn, below, brecOn, noConfusion(Type), ctorIdx,
-- ctorElim(Type), ctor elim/injEq/inj/sizeOf_spec, _sizeOf_*, the unsafe `ctorIdx._impl`.
inductive Tree where
  | leaf
  | node (l r : Tree)

-- [C07] Structural recursion (compiled via `Tree.brecOn`, plus `match_1`, `_f`, `_sunfold`,
-- `_unsafe_rec`); `simp [Tree.size]` below realizes the equation lemmas `eq_1`, `eq_2`.
-- [C31] The structural-recursion helpers `Tree.brecOn.go`/`Tree.brecOn.eq` (known issue).
def Tree.size : Tree → Nat
  | .leaf => 1
  | .node l r => l.size + r.size + 1

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  cases t <;> simp [Tree.size]

-- [C08] Nested inductive (through `List`): auxiliary `rec_1`, `below_1`, `brecOn_1`, `_sizeOf_2`.
inductive Rose where
  | node (cs : List Rose)

-- [C09] Mutual inductive predicates.
mutual
inductive Even : Nat → Prop
  | zero : Even 0
  | succ : Odd n → Even (n + 1)
inductive Odd : Nat → Prop
  | succ : Even n → Odd (n + 1)
end

-- [C10] `match_` auxiliary of a pattern-matching definition.
def isZero : Nat → Bool
  | 0 => true
  | _ => false

-- [C11] Proof auxiliaries abstracted out of a definition: the public `first._proof_2` folds
-- into `first`; the private `_private.Toy.Fold.0.Fold.first._proof_1` is transparent (known
-- limitation: the prefix walk stops at `_private`), so its dependencies (omega lemmas) pass
-- through to `first`.
def first (n : Nat) : Fin (n + 1) := ⟨0, by omega⟩

-- [C12] Well-founded recursion on two arguments: `_unary`, `_unary._proof_1`, `eq_def` (used
-- below), and functional induction `induct` (used below).
set_option linter.unusedVariables false in
def gcd' (a b : Nat) : Nat :=
  if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem gcd'_zero (a : Nat) : gcd' a 0 = a := by
  rw [gcd'.eq_def]; simp

theorem gcd'_le (a b : Nat) : 0 ≤ gcd' a b := by
  induction a, b using gcd'.induct <;> omega

-- [C13] Deriving handlers on a structure and an enumeration. The derived instances are nodes;
-- their bodies (`instReprColor.repr`, `instBEqColor.beq`, ...) share the deriving clause's range
-- and fold by prefix-range. Known issue: `instInhabitedColor.default` has no range and stays a
-- node; so does the enum lemma `Dir.ofNat_ctorIdx`.
structure Color where
  r : Nat
  g : Nat
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

inductive Dir where
  | north | south
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited, Ord

-- [C14] `partial def`: an opaque node with an `_unsafe_rec` auxiliary.
partial def loop (n : Nat) : Nat := if n > 100 then n else loop (2 * n + 1)

-- [C15] A `meta` definition (`fl.meta`), and a notation: its syntax kind `«term⦃_⦄»` is a meta
-- node; the macro rules / unexpander `_aux_…` helpers are transparent.
meta def metaHelper : Nat := 3
notation "⦃" x "⦄" => P2.mk x 0
def viaNotation : P2 := ⦃1⦄

-- [C16] Other kinds: axiom, opaque, unsafe (members.tsv column 5), abbrev.
axiom toyAxiom : 1 + 1 = 2
opaque toyOpaque : Nat
unsafe def toyUnsafe : Nat := 1
abbrev NatAlias := Nat

-- [C28] A `where` helper is a node of its own (own range).
def outer (n : Nat) : Nat := inner n
where inner (k : Nat) : Nat := k + 1

-- [C35] Diamonds whose structure has a docstring or an attribute: its declaration range then
-- differs from the range of the generated `toC`, so prefix-range cannot fold it. v1 folds
-- non-subobject parent projections by `getStructureParentInfo` (role projection, rule
-- parent-proj) and keeps their value, so the structure → parent edge exists.
/-- A documented diamond. -/
structure E extends B, C
@[ext] structure F extends B, C
class SR (α : Type) where
  r : α
class SR2 (α : Type) extends SR α where
  r2 : α
class SR3 (α : Type) extends SR α where
  r3 : α
/-- A documented class diamond. -/
class CR (α : Type) extends SR2 α, SR3 α

-- [C36] Human-written declarations named like generated companions are nodes (v1): an `ofNat`
-- with its own range, and `rec_…`/`below_…` names without the generated numeric suffix.
structure Money where
  cents : Nat
/-- Human-written conversion. -/
def Money.ofNat (n : Nat) : Money := ⟨n * 100 + 1⟩
theorem Money.ofNat_cents (n : Nat) : (Money.ofNat n).cents = n * 100 + 1 := rfl
theorem Tree.rec_leaf {motive : Tree → Sort u} (hl : motive .leaf)
    (hn : ∀ l r, motive l → motive r → motive (.node l r)) :
    Tree.rec (motive := motive) hl hn .leaf = hl := rfl
theorem Tree.below_trivial : True := trivial

-- [C38] Helpers whose values are not dependencies: the autoParam syntax `Pos.pos._autoParam` and
-- the macro rules of a notation declared in namespace `P3` fold into their declaration but add no
-- edges (`Syntax` trees), and the unsafe `Tree.ctorIdx._impl` adds no `getObjTagNat` edge.
structure Pos where
  n : Nat
  pos : 0 < n := by decide
namespace P3
notation "⟪" x "⟫" => P3.mk ⟨x, x⟩ x
end P3
def viaP3Notation : P3 := ⟪1⟫

-- [C40] A Prop-valued instance declared with `def` (a defnInfo, not a theorem) is a prop_instance.
set_option linter.defProp false in
set_option warn.classDefReducibility false in
def nonemptyMoney : Nonempty Money := ⟨⟨0⟩⟩
attribute [instance] nonemptyMoney

end Fold
end

-- [C30] A public but non-exposed definition: rewriting with its unfolding lemma inside a proof
-- realizes it privately (`_private.Toy.Fold.0.Fold.tri.eq_def`), and the matcher and its
-- splitter are private too. Known issue: the private `eq_def`/`splitter` become range-less nodes.
public section
namespace Fold
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n + 1

theorem tri_two : tri 2 = 3 := by rw [tri.eq_def]; rfl

-- [C22] Outside `@[expose]`, the proof is abstracted into a private auxiliary
-- (`_private.Toy.Fold.0.Fold.sorryInPrivAux._proof_1`, transparent); its `sorry` still marks the
-- definition through pass-through. The build warns about the sorry; that is intended.
def sorryInPrivAux (n : Nat) : Fin (n + 1) := ⟨0, Nat.lt_of_lt_of_le sorry (Nat.le_refl _)⟩
end Fold
end
