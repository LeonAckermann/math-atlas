#!/usr/bin/env python3
"""Compare blame.py's classical/choice-free verdicts with Lean's own `#print axioms`.

    lean --json OUT/Check.lean > OUT/axioms.jsonl      # (inside `lake env` for Mathlib)
    python3 check_axioms.py OUT

Writes OUT/validation.md and OUT/validation.json; exits 1 if any verdict disagrees with Lean.
"""
import json
import re
import sys
from pathlib import Path

out = Path(sys.argv[1])
sample = json.loads((out / "sample.json").read_text())
names = sample["classical"] + sample["free"]
first_line = sample["header_lines"] + 1                      # 1-based line of the first #print axioms
by_line, errors = {}, []
for raw in (out / "axioms.jsonl").read_text().splitlines():
    try:
        msg = json.loads(raw)
    except json.JSONDecodeError:
        continue
    line = msg.get("pos", {}).get("line", 0)
    if msg.get("severity") == "error":
        errors.append(f"line {line}: {msg.get('data', '')[:200]}")
        continue
    m = re.search(r"(depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", msg.get("data", ""), re.S)
    if m:
        by_line[line] = "Classical.choice" in (m.group(2) or "")
rows, agree, checked = [], 0, 0
for k, n in enumerate(names):
    predicted = k < len(sample["classical"])
    got = by_line.get(first_line + k)
    if got is None:
        rows.append((n, predicted, None)); continue
    checked += 1; agree += got == predicted
    if got != predicted:
        rows.append((n, predicted, got))
res = {"checked": checked, "agree": agree, "sampled": len(names), "lean_errors": len(errors),
       "disagreements": [{"name": n, "predicted_classical": p, "lean_classical": g} for n, p, g in rows if g is not None],
       "unchecked": [n for n, _p, g in rows if g is None]}
(out / "validation.json").write_text(json.dumps(res, indent=1))
md = [f"## Check against Lean's `#print axioms`", "",
      f"{agree} of {checked} sampled theorems agree ({agree / max(checked, 1):.1%}); "
      f"{len(names) - checked} could not be checked; {len(errors)} Lean errors.", ""]
md += [f"- disagreement: `{d['name']}` predicted classical={d['predicted_classical']}, Lean says {d['lean_classical']}" for d in res["disagreements"][:20]]
md += [f"- error: {e}" for e in errors[:5]]
(out / "validation.md").write_text("\n".join(md) + "\n")
print("\n".join(md))
sys.exit(1 if res["disagreements"] or checked == 0 else 0)
