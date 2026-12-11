set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Some text before the heading.

# Verso notes on `List.map` and $`x^2`

More text.
-/
-- [C44] Verso: the first level-1 heading wins even after text, as for Markdown docs; its inline
-- code keeps backticks and inline math gets `$…$`.

def versoHeadDummy : Nat := 0
