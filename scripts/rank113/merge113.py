# Writes Class113.pieces.lean.in from the steps 2, 3 and 4 (Paso2-4.lean.in).
import re, subprocess, sys
def body(f):
    s = open(f, encoding="utf-8").read()
    i = s.index("open CongruentNumberCurves.RankV2.SecondDescent") + len("open CongruentNumberCurves.RankV2.SecondDescent")
    j = s.rindex("end CongruentNumberCurves.RankV2.Class113")
    b = s[i:j]
    b = "\n".join(l for l in b.splitlines() if not l.startswith("#print"))
    return b.strip("\n")
pieces = {"Paso2.lean.in": "Step 2: the cover", "Paso3.lean.in": "Step 3: the square class of the tangent",
          "Paso4.lean.in": "Step 4: from the 16 cases of `reduce` to two"}
extra = ""
for f, title in pieces.items():
    extra += f"\n\n/-! ## {title} -/\n\n" + body(f)
extra = extra.replace("Twelve have no points", "Eight have no points")
extra = extra.replace("/-- `p·κ = κ'·w²`", "set_option linter.unusedTactic false in\nset_option linter.unreachableTactic false in\n/-- `p·κ = κ'·w²`", 1)
open("Class113.pieces.lean.in", "w", encoding="utf-8").write(extra + "\n")
