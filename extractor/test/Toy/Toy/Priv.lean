import Toy.Basic
/-! This module doc is a deliberately long first sentence without any heading, written so that the extracted doc_title must be cut at one hundred and twenty code points. -/
-- [C26] doc_title: longer than 120 code points → the first 119 plus "…".

-- [C17] Same private name as `helper` in Toy.Basic: distinct kernel names
-- (`_private.Toy.Basic.0.helper` vs `_private.Toy.Priv.0.helper`), same display name `helper`.
private theorem helper (n : Nat) : 0 + n = n := Nat.zero_add n

theorem usesPrivHelper (n : Nat) : 0 + n = n := helper n

-- [C17] A private definition's `match_1` folds into it (the prefix walk stops only at the
-- `_private.<Module>.0` prefix itself).
private def privMatch : Nat → Bool
  | 0 => true
  | _ => false
