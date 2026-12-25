"""Writes HardPrimes/P<p>/ClassDp.lean (class d = p, on CheckDp) from data/dp_<p>.json and the templates of 113.
Usage: python gen_dp.py p"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.normpath(os.path.join(HERE, "..", "..")); DATA = os.path.join(HERE, "data")
import re, sys, json, os
sys.path.insert(0, os.path.join(REPO, "scripts")); import gen_second_descent as gsd
p = int(sys.argv[1])
J = json.load(open(DATA + f"/dp_{p}.json"))
r, s, P = J["r"], J["s"], J["P"]
NS = f"CongruentNumberCurves.RankV2.HardPrimes.P{p}"
T113 = REPO + "/scripts/rank113/"
head = open(T113 + "Class113.head.lean.in").read()
pieces = open(T113 + "Class113.pieces.lean.in").read()
def num(t):
    t = re.sub(r"\b452\b", str(4*p), t); t = re.sub(r"\b226\b", str(2*p), t); t = re.sub(r"\b113\b", str(p), t)
    return t
KL = [1, -1, 2, -2, p, -p, 2*p, -2*p]
def sq(x): return (2 if x % 4 == 0 else 1) * (p if x % (p*p) == 0 else 1)
def red(x): return x // (sq(x)**2)
def mask(vals):
    m = 0
    for v in vals: m |= 1 << v
    return m
def sqmask(k): return mask(k*w*w % P for w in range(P))
def tup(v): return f"({v[0]}, {v[1]}, {v[2]})"
def kpow(d):
    d = abs(d); k = 0; x = 1
    while x % d: x *= 2*p; k += 1
    return k
L = []
L.append(f"""/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.ExactRankShift
public import CongruentNumberCurves.RankV2.HardPrimes.CheckDp
public import CongruentNumberCurves.RankV2.HardPrimes.P{p}.ClassLemma

/-!
# The class `d = {p}` of `E′ : Y² = X³ + 4·{p}²·X` (written by `gen_dp.py`)

`N² = {p}·M⁴ + {4*p}·e⁴` has no solution with `M, e` coprime. `reduce` with `(r, s) = ({r}, {s})` leaves
`t ∈ {{-1, -{p}}}`; `(M + e)² + e²` lies in a class `δ ∈ {{1, 2, {p}, {2*p}}}` (the cover); each tangent of the cone
`t·M² = q1({r}, {s}, a, b)` has its square classes by `classZ`; the check `CheckDp.caseCheck` modulo `{P}` is run by
the kernel.
-/

@[expose] public section

namespace {NS}

open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.HardPrimes
""")
# ---- A_class (from the template) ----
i0 = head.index("/-! ## The class of `A = (M + e)² + e²`")
L.append(num(head[i0:]).replace("prime113", "primeP").replace("class_113", "class_p"))
# ---- cover ----
DEL = {1: (1, 0), 2: (1, 1), p: (r, s), 2*p: (r + s, s - r)}
def divs(n): return [d for d in range(1, n + 1) if n % d == 0]
LL = []
for delta in (1, 2, p, 2*p):
    rd, sd = DEL[delta]
    for t0 in divs(2*delta):
        for t1 in (t0, -t0):
            m = mask((((rd*(x*x-y*y) - 2*sd*x*y) % P) * P + ((sd*(x*x-y*y) + 2*rd*x*y) % P))
                     for x in range(P) for y in range(P) if x % 2 or y % 2)
            LL.append((t1, rd, sd, m))
assert [tuple(x[:3]) for x in LL] == [tuple(x) for x in J["LL"]]
cov = pieces[:pieces.index("/-! ## Step 3")]
cov = cov.replace("T113", "Tcov").replace("(same order as `LL113`)", "(same order as `LLcov`)")
cov = re.sub(r"def Tcov : List \(Int × Int × Int\) :=\n  \[.*?\]", "def Tcov : List (Int × Int × Int) :=\n  [" + ", ".join(f"({a}, {b}, {c})" for a, b, c, _ in LL) + "]", cov, flags=re.S)
cov = cov.replace("(r := 7) (s := 8)", f"(r := {r}) (s := {s})").replace("refine ⟨t1, 7, 8,", f"refine ⟨t1, {r}, {s},")
cov = cov.replace("(r := 15) (s := 1)", f"(r := {r+s}) (s := {s-r})").replace("refine ⟨t1, 15, 1,", f"refine ⟨t1, {r+s}, {s-r},")
L.append(num(cov))
# ---- step 4: reduce ----
LIVE = {(1, 1), (1, -1), (1, p), (1, -p), (2, 2), (2, -2), (2, 2*p), (2, -2*p)}
texts, uses = [], []
for G in (1, 2):
    for t0 in (1, 2, p, 2*p):
        for t in (t0, -t0):
            if (G, t) in LIVE:
                tt = t // G; br = "Or.inl" if abs(tt) == 1 else "Or.inr"; nz = f"(show ({G} : ℤ) ≠ 0 by norm_num)"
                if t < 0:
                    uses.append(f"  · exact ⟨a, b, hab, {br} ⟨mul_left_cancel₀ {nz} (by linear_combination h1),\n"
                                f"      mul_left_cancel₀ {nz} (by linear_combination h2)⟩⟩")
                else:
                    uses.append(f"  · exact ⟨b, -a, hab.symm.neg_right, {br} ⟨mul_left_cancel₀ {nz}\n"
                                f"      (by rw [p4_q1_rot]; linear_combination -h1),\n"
                                f"      mul_left_cancel₀ {nz} (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩")
            else:
                name, pp, text = gsd.case(p, p, r, s, 2, G, t)
                texts.append(text.replace("theorem case_", "theorem p4_case_"))
                uses.append(f"  · exact (p4_case_{name[5:]} a b M e (not_both_dvd (p := {pp}) (by norm_num) hab)\n"
                            f"      (not_both_dvd (p := {pp}) (by norm_num) hMe) (by linear_combination h1)\n"
                            f"      (by linear_combination h2)).elim")
L.append("""
/-! ## From the 16 cases of `reduce` to two -/

theorem p4_q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem p4_q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring
""" + "".join(texts) + f"""
theorem reduceP {{M e N : ℤ}} (hMe : IsCoprime M e)
    (hN : N * N = {p} * (M * M * (M * M)) + {4*p} * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 {r} {s} a b ∧ 2 * -1 * e * e = q2 {r} {s} a b) ∨
       (-{p} * M * M = q1 {r} {s} a b ∧ 2 * -{p} * e * e = q2 {r} {s} a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := {r}) (s := {s}) (m := 2) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 2) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := {2*p})
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 2 = {{1, 2}} from by decide +kernel] at hGd
  rw [show Nat.divisors {2*p} = {{1, 2, {p}, {2*p}}} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
""" + "\n".join(uses) + "\n")
# ---- data and tangents ----
L.append(f"""
/-! ## Data (written by `gen_dp.py` from `dp.py`) -/

/-- `(t₁, r, s, mask of the pairs (q1, q2) modulo {P})` for the four classes `δ` and every `t₁ ∣ 2δ`. -/
def LLcov : List (Int × Int × Int × Nat) :=
  [{", ".join(f"({a}, {b}, {c}, {m})" for a, b, c, m in LL)}]

def LJ : List (Int × Nat) := LLcov.map fun q => (q.1, q.2.2.2)

theorem ljOk_cov : ljOk {P} LLcov = true := by decide +kernel

theorem Tcov_eq : Tcov = LLcov.map (fun q => (q.1, q.2.1, q.2.2.1)) := by decide +kernel

/-- A tangent of the cone `t·M² = q1({r}, {s}, a, b)` with `T·S − c·R² = D·(t·M² − q1)`: the square classes of `T`
and `S` (or `T = R = 0`). -/
theorem tan_class {{t c D det x1 y1 z1 x2 y2 z2 : ℤ}} {{k : ℕ}} {{g : Tan}}
    (hc : c ∈ cl_KL) (hc0 : c ≠ 0)
    (hid : ∀ M a b : ℤ, D * (t * M * M - q1 {r} {s} a b) =
      lin g.T M a b * lin g.S M a b - c * (lin g.R M a b * lin g.R M a b))
    (hk1 : g.KK.map (·.1) = cl_KL) (hk2 : ∀ q ∈ g.KK, q.2.1 = cl_red (c * q.1))
    (hdet : det ∣ {2*p} ^ k)
    (ha : ∀ M a b : ℤ, det * a = x1 * lin g.T M a b + y1 * lin g.S M a b + z1 * lin g.R M a b)
    (hb : ∀ M a b : ℤ, det * b = x2 * lin g.T M a b + y2 * lin g.S M a b + z2 * lin g.R M a b)
    {{M a b : ℤ}} (hab : IsCoprime a b) (h1 : t * M * M = q1 {r} {s} a b) :
    (lin g.T M a b = 0 ∧ lin g.R M a b = 0) ∨
      ∃ q ∈ g.KK, ∃ u v : Int, lin g.T M a b = q.1 * u * u ∧ lin g.S M a b = q.2.1 * v * v := by
  have hTS : lin g.T M a b * lin g.S M a b = c * (lin g.R M a b * lin g.R M a b) := by
    have := hid M a b
    rw [h1, sub_self, mul_zero] at this
    linear_combination -this
  by_cases hT : lin g.T M a b = 0
  · left
    refine ⟨hT, ?_⟩
    rw [hT, zero_mul] at hTS
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTS.symm).resolve_left hc0)
  · right
    obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ hc hT hTS
      (cd_genZ hab hdet ⟨x1, y1, z1, ha M a b⟩ ⟨x2, y2, z2, hb M a b⟩)
    rw [← hk1, List.mem_map] at hκ
    obtain ⟨q, hq, rfl⟩ := hκ
    exact ⟨q, hq, u, v, hu, by rw [hv, hk2 q hq]⟩

theorem even_of_coprime {{x y : ℤ}} (h : IsCoprime x y) : ¬((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) := by
  simpa using not_both_dvd Nat.prime_two h
""")
casos = []
for t, nombre in ((-1, "m1"), (-p, "mp")):
    tg = J["cases"][str(t)]
    nombres = []
    for i, o in enumerate(tg):
        T, S, R, c, D, d, A = o["T"], o["S"], o["R"], o["c"], o["D"], o["det"], o["adj"]
        assert c in KL
        KK = [(k, red(c*k), sqmask(k), sqmask(red(c*k))) for k in KL]
        nm = f"g_{nombre}_{i}"; nombres.append(nm)
        k = kpow(d)
        L.append(f"""
/-- Tangent {i} of `t = {t}`: `T·S − {c}·R² = {D}·(t·M² − q1)`, `det = {d}`. -/
def {nm} : Tan := ⟨{tup(T)}, {tup(S)}, {tup(R)},
  [{", ".join(f"({a}, {b}, {m1}, {m2})" for a, b, m1, m2 in KK)}]⟩

theorem {nm}_km : kmOk {P} {nm}.KK = true := by decide +kernel

theorem {nm}_ok {{M a b : ℤ}} (hab : IsCoprime a b) (h1 : {t} * M * M = q1 {r} {s} a b) :
    tanOk {P} {nm} M a b = true :=
  tanOk_of (by norm_num) {nm}_km (tan_class (t := {t}) (c := {c}) (D := {D}) (det := {d}) (k := {k})
    (by decide +kernel) (by norm_num)
    (fun M a b => by simp only [{nm}, lin, q1]; ring) (by decide +kernel) (by decide +kernel)
    ⟨{(2*p)**k // d}, by norm_num⟩
    (fun M a b => by simp only [{nm}, lin]; ring) (fun M a b => by simp only [{nm}, lin]; ring)
    (x1 := {A[1][0]}) (y1 := {A[1][1]}) (z1 := {A[1][2]}) (x2 := {A[2][0]}) (y2 := {A[2][1]}) (z2 := {A[2][2]})
    hab h1)
""")
    L.append(f"""
def TL_{nombre} : List Tan := [{", ".join(nombres)}]

theorem check_{nombre} : caseCheck {P} {r} {s} ({t}) TL_{nombre} LJ = true := by decide +kernel

theorem TL_{nombre}_ok {{M a b : ℤ}} (hab : IsCoprime a b) (h1 : {t} * M * M = q1 {r} {s} a b) :
    ∀ g ∈ TL_{nombre}, tanOk {P} g M a b = true := by
  intro g hg
  simp only [TL_{nombre}, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {" | ".join(["rfl"] * len(nombres))}
  {chr(10).join(("  " if j else "") + f"· exact {n}_ok hab h1" for j, n in enumerate(nombres)) if len(nombres) > 1 else f"exact {nombres[0]}_ok hab h1"}
""")
L.append(f"""
/-! ## Assembly -/

/-- **The class `d = {p}`.** `N² = {p}·M⁴ + {4*p}·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart_dp {{M e N : ℤ}} (hMe : IsCoprime M e)
    (hN : N * N = {p} * (M * M * (M * M)) + {4*p} * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, hcase⟩ := reduceP hMe hN
  obtain ⟨δ, w, hδ, hA⟩ := A_class hMe hN
  obtain ⟨t1, r, s, a1, b1, hT, hab1, h1', h2'⟩ := cover hMe hδ hA
  rw [Tcov_eq, List.mem_map] at hT
  obtain ⟨⟨t1', r', s', m⟩, hq, hq'⟩ := hT
  simp only [Prod.mk.injEq] at hq'
  obtain ⟨e1, e2, e3⟩ := hq'
  subst e1 e2 e3
  have hL : coverOk {P} LJ M e = true :=
    List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨_, hq, rfl⟩,
      cover_of_ok (by norm_num) ljOk_cov hq hab1 (by norm_num) h1' h2'⟩
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_tuple (by norm_num) (by norm_num) check_m1 (even_of_coprime hab) (even_of_coprime hMe) h1 h2
      (TL_m1_ok hab h1) hL
  · exact no_tuple (by norm_num) (by norm_num) check_mp (even_of_coprime hab) (even_of_coprime hMe) h1 h2
      (TL_mp_ok hab h1) hL

end {NS}
""")
out = "\n".join(L)
d = REPO + f"/CongruentNumberCurves/RankV2/HardPrimes/P{p}"; os.makedirs(d, exist_ok=True)
open(d + "/ClassDp.lean", "w").write(out + "\n")
print(d + "/ClassDp.lean", len(out.splitlines()), "lines")
