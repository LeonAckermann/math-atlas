module
public import Lean
public section
open Lean
/-- a custom tag attribute registered via `initialize` (the pattern Mathlib uses for its attributes) -/
initialize toyAttr : TagAttribute ← registerTagAttribute `toy "toy attribute"
