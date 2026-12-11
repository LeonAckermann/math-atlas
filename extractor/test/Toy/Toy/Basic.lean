module
-- The original M0 toy cases (a module-system file with no module doc: doc_title null [C26]).
-- Case ids refer to extractor/test/check_toy.py.
public meta import Toy.Ext
@[expose] public section
-- [C04] class with a Prop field (`mul_assoc` is a projection too)
/-- A semigroup-like class. -/
class MyMul (α : Type) where
  mul : α → α → α
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)

/-! # A heading after the first declaration is a section divider, not the module title -/
-- [C26] so Toy.Basic's doc_title stays null (v1: only a module doc before the first declaration)

-- [C01, C13] structure; `deriving Repr, DecidableEq` gives top-level instances whose helper
-- `instReprPt.repr` / `instDecidableEqPt.decEq` share the instance's range (prefix-range)
/-- Points in the plane. -/
structure Pt where
  x : Nat
  y : Nat
deriving Repr, DecidableEq

def Pt.add (p q : Pt) : Pt := ⟨p.x + q.x, p.y + q.y⟩

-- [C04] anonymous instance (`instMyMulPt`) with a proof auxiliary
instance : MyMul Pt where
  mul := Pt.add
  mul_assoc a b c := by cases a; cases b; cases c; simp [Pt.add, Nat.add_assoc]

-- [C17] private theorem (same private name as in Toy.Priv)
private theorem helper (n : Nat) : n + 0 = n := by simp

-- [C21, C29] simp lemma carrying the custom `toy` attribute
@[simp, toy] theorem Pt.add_x (p q : Pt) : (p.add q).x = p.x + q.x := rfl

theorem Pt.add_comm (p q : Pt) : p.add q = q.add p := by
  cases p; cases q; simp only [Pt.add, Pt.mk.injEq]; constructor <;> exact Nat.add_comm _ _

-- [C12] structural recursion: eq_N, _f, _sunfold, _unsafe_rec, match_1, and `induct` (used below)
def fib : Nat → Nat
  | 0 => 0 | 1 => 1 | n+2 => fib n + fib (n+1)

-- [C11, C17] the proof's private `_proof_` auxiliaries and the private `fib.match_1.eq_N` /
-- `splitter` realized here are transparent; their dependencies pass through to `fib_pos`
theorem fib_pos (n : Nat) (h : 0 < n) : 0 < fib n := by
  induction n using fib.induct with
  | case1 => omega
  | case2 => decide
  | case3 n ih1 ih2 => simp only [fib]; have := helper n; omega

-- [C18] eta-expanded deprecated alias: folded into `Pt.add_comm` with role `alias`
@[deprecated Pt.add_comm (since := "2026-12-01")] theorem Pt.add_comm' (p q : Pt) : p.add q = q.add p := Pt.add_comm p q
end
