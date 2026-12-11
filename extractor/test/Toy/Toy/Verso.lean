set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Verso module docs keep *emphasis* text, `code` and [link text](https://example.org) in titles. The second sentence is not part of the title.

* a list item
-/
-- [C44] doc_title from a Verso module doc (`set_option doc.verso true`, stored by
-- `versoModuleDocExt`, not `getModuleDoc?`): no heading in the first snippet, so its first
-- sentence wins; emphasis and links keep only their text, code its backticks.

def versoDummy : Nat := 0

/-!
# A later Verso snippet after the first declaration is a section divider, not a title
-/
