# Writes Class113.lean.in: the check modulo 32 of the class d = 113 and its soundness.
P = 32
def q1(r, s, a, b): return r*(a*a-b*b) - 2*s*a*b
def q2(r, s, a, b): return s*(a*a-b*b) + 2*r*a*b
DELTA = {1: (1, 0), 2: (1, 1), 113: (7, 8), 226: (15, 1)}
KA = [1, -1, 2, -2, 113, -113, 226, -226]
def divs(n): return [d for d in range(1, n+1) if n % d == 0]
def mask(vals):
    m = 0
    for v in vals: m |= 1 << v
    return m
LL = []
for delta, (r, s) in DELTA.items():
    for t0 in divs(2*delta):
        for t1 in (t0, -t0):
            m = mask(q1(r, s, x, y) % P * P + q2(r, s, x, y) % P
                     for x in range(P) for y in range(P) if x % 2 or y % 2)
            LL.append(f"({t1}, {r}, {s}, {m})")
full = (1 << P) - 1
KKm1 = [f"({k}, {mask(k*w*w % P for w in range(P))}, {full})" for k in KA]
KKm113 = [f"({k}, {mask(k*w*w % P for w in range(P))}, {mask(k*w*w % P for w in range(P))})" for k in KA]
head = open("Class113.head.lean.in", encoding="utf-8").read() + open("Class113.pieces.lean.in", encoding="utf-8").read()
data = f"""
/-! ## Data (written by `gen_class113.py`) -/

/-- `(κ, mask of κ·w², mask of c·κ·w²)` for `t = -1` (no condition on `S`, `c = 0`). -/
def KKm1 : List (Int × Nat × Nat) :=
  [{", ".join(KKm1)}]

/-- `(κ, mask of κ·w², mask of κ·w²)` for `t = -113` (`c = 1`). -/
def KKm113 : List (Int × Nat × Nat) :=
  [{", ".join(KKm113)}]

/-- `(t₁, r, s, mask of the pairs (q1, q2))` for the four classes `δ` and every `t₁ ∣ 2δ`. -/
def LL113 : List (Int × Int × Int × Nat) :=
  [{", ".join(LL)}]

theorem kmOk_m1 : kmOk 0 KKm1 = true := by decide +kernel
theorem kmOk_m113 : kmOk 1 KKm113 = true := by decide +kernel
theorem ljOk_113 : ljOk LL113 = true := by decide +kernel

theorem check_m1 : caseCheck (-1) (-8) 115 (-309) 0 0 0 (KKm1.map (·.2))
    (LL113.map fun q => (q.1, q.2.2.2)) = true := by decide +kernel
theorem check_m113 : caseCheck (-113) (-13) (-1) (-4) (-91) 7 (-44) (KKm113.map (·.2))
    (LL113.map fun q => (q.1, q.2.2.2)) = true := by decide +kernel

end CongruentNumberCurves.RankV2.Class113
"""
data = data.replace("end CongruentNumberCurves.RankV2.Class113", open("Class113.tail.lean.in", encoding="utf-8").read() + "end CongruentNumberCurves.RankV2.Class113")
open("Class113.lean.in", "w", encoding="utf-8").write(head + data)
print("ok", len(LL))
