set_option doc.verso true
set_option doc.verso.suggestions false

/-!
~~~ A tilde run and a \`\`\` run in Verso text are plain text, not code fences.

# Verso edge title ##
-/
-- [C44] Verso: the title comes from the snippet structure, not from re-parsed Markdown, so a
-- paragraph starting with `~~~` does not open a fence that hides the heading; a closing `#` run
-- after whitespace is dropped from the section title, as for Markdown.

def versoEdgeDummy : Nat := 0
