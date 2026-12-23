"""Write the modules CongruentNumberCurves/RankV2/Rank113/*.lean from the generated files.

Inputs (scripts/rank113/): ClassLemma.lean.in, ConeDet.lean.in, Class113.lean.in (gen_class113.py),
Class2.lean.in (gen_class2.py), glue2_tail.lean.in, Class226.lean.in (gen226.py), glue226_tail.lean.in.
Each input is a plain Lean file; this script adds the licence header, `module`, `public import` and
`@[expose] public section`, and drops `#print axioms`. Usage: assemble_rank113.py <repo root>
"""
import os, re, sys
ROOT = sys.argv[1] if len(sys.argv) > 1 else "."
SRC = os.path.join(ROOT, "scripts", "rank113")
DST = os.path.join(ROOT, "CongruentNumberCurves", "RankV2", "Rank113")
HEAD = """/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

"""
P = "CongruentNumberCurves.RankV2.Rank113."

def split(src):
    imports, rest = [], []
    for line in src.splitlines():
        if line.startswith("import "):
            imports.append(line[len("import "):].strip())
        elif line.startswith("#print axioms"):
            continue
        else:
            rest.append(line)
    body = "\n".join(rest).strip("\n")
    m = re.match(r"(/-!.*?-/)\n", body, re.S)
    assert m, "no module docstring"
    doc, body = m.group(1), body[m.end():]
    assert "PRIVATE" not in doc + body and "BORRADOR" not in doc + body
    return imports, doc, body.strip("\n")

def build(name, parts, extra=()):
    imports, docs, bodies = [], [], []
    for i, p in enumerate(parts):
        src = open(os.path.join(SRC, p), encoding="utf-8").read()
        if p == "Class113.lean.in":  # the rank assembly is in Rank113.lean
            cut = src.index("\n/-! ## Rank of `E_113`")
            src = src[:cut] + "\n\nend CongruentNumberCurves.RankV2.Class113\n"
        if p.startswith("glue"):
            im, doc = [], None
            body = "\n".join(l for l in src.splitlines() if not l.startswith("#print axioms")).strip("\n")
        else:
            im, doc, body = split(src)
        for x in im:
            if x not in imports: imports.append(x)
        if doc: docs.append(doc)
        bodies.append(body)
    imports += [P + e for e in extra]
    out = HEAD + "".join(f"public import {x}\n" for x in imports) + "\n" + docs[0] + "\n\n@[expose] public section\n\n" + \
        "\n\n".join(bodies) + "\n"
    open(os.path.join(DST, name), "w", encoding="utf-8", newline="\n").write(out)
    print(name, len(out.splitlines()), "lines")

os.makedirs(DST, exist_ok=True)
build("ClassLemma.lean", ["ClassLemma.lean.in"])
build("ConeDet.lean", ["ConeDet.lean.in"])
build("ClassD113.lean", ["Class113.lean.in"])
build("ClassD2.lean", ["Class2.lean.in", "glue2_tail.lean.in"], ["ClassLemma", "ConeDet"])
build("ClassD226.lean", ["Class226.lean.in", "glue226_tail.lean.in"], ["ClassLemma", "ConeDet"])
