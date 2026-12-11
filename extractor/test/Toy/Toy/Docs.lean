/-!   -/
/-!
#hashtag without a space is not a heading
Some text before the heading.

```
# a shell comment in a code fence is not a heading
```

  #   Notes on C#   ##
-/
-- [C26] doc_title: the blank first module doc is skipped; in the second one the first level-1 ATX
-- heading wins even though it is not on the first line, and a `#` line inside a code fence does
-- not count. Indent, inner whitespace runs and the closing `#`s are normalised, but the `#` of
-- `C#` is kept (the closing run must follow whitespace): "Notes on C#".

def docsDummy : Nat := 0
