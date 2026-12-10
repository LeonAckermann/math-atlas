module
public meta import Toy.Ext
@[expose] public section
/-- A semigroup-like class. -/
class MyMul (α : Type) where
  mul : α → α → α
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)

/-- Points in the plane. -/
structure Pt where
  x : Nat
  y : Nat
deriving Repr, DecidableEq

def Pt.add (p q : Pt) : Pt := ⟨p.x + q.x, p.y + q.y⟩

instance : MyMul Pt where
  mul := Pt.add
  mul_assoc a b c := by cases a; cases b; cases c; simp [Pt.add, Nat.add_assoc]

private theorem helper (n : Nat) : n + 0 = n := by simp

@[simp, toy] theorem Pt.add_x (p q : Pt) : (p.add q).x = p.x + q.x := rfl

theorem Pt.add_comm (p q : Pt) : p.add q = q.add p := by
  cases p; cases q; simp only [Pt.add, Pt.mk.injEq]; constructor <;> exact Nat.add_comm _ _

def fib : Nat → Nat
  | 0 => 0 | 1 => 1 | n+2 => fib n + fib (n+1)

theorem fib_pos (n : Nat) (h : 0 < n) : 0 < fib n := by
  induction n using fib.induct with
  | case1 => omega
  | case2 => decide
  | case3 n ih1 ih2 => simp only [fib]; have := helper n; omega

@[deprecated Pt.add_comm (since := "2026-12-01")] theorem Pt.add_comm' (p q : Pt) : p.add q = q.add p := Pt.add_comm p q
end
