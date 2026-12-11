module
public import Lean
/-! Environment-extension test (toy v1.5): a custom attribute registered
through `initialize`. This is the pattern Mathlib uses for its attributes; importing this module
only works if the extractor runs environment-extension initializers. -/
-- [C26] doc_title fallback: no heading, so the first sentence (joined across lines; the `.` in
-- `v1.5` is not a sentence end) becomes the title. [C29] custom attribute via `initialize`.
public section
open Lean
/-- a custom tag attribute registered via `initialize` (the pattern Mathlib uses for its attributes) -/
initialize toyAttr : TagAttribute ← registerTagAttribute `toy "toy attribute"
