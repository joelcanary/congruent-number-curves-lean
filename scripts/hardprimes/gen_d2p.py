"""Writes HardPrimes/P<p>/ClassD2p.lean (class d = 2p, on CheckD2p) from data/d2p_<p>.json. Usage: python gen_d2p.py p"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.normpath(os.path.join(HERE, "..", "..")); DATA = os.path.join(HERE, "data")
import sys, json, os, re
sys.path.insert(0, os.path.join(REPO, "scripts")); import gen_second_descent as gsd
p = int(sys.argv[1]); q2p = 2*p
J = json.load(open(DATA + f"/d2p_{p}.json"))
r, s, P = J["r"], J["s"], J["P"]; rp, sp_ = J["rp"], J["sp"]
SR = f"({r})" if r < 0 else str(r); SS = f"({s})" if s < 0 else str(s)
assert P == 64
NS = f"CongruentNumberCurves.RankV2.HardPrimes.P{p}"
KL = [1, -1, 2, -2, p, -p, 2*p, -2*p]
def sqz(x): return (2 if x % 4 == 0 else 1) * (p if x % (p*p) == 0 else 1)
def red(x): return x // (sqz(x)**2)
def mask(vals):
    m = 0
    for v in vals: m |= 1 << v
    return m
def sqmask(k): return mask(k*w*w % P for w in range(P))
def gmul(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
U = [(1, 0), (0, 1), (-1, 0), (0, -1)]; QG = [(1, 1), (rp, sp_), (rp, -sp_)]
def kg(x):
    k = U[x[0]]
    for j in range(3):
        if x[1+j]: k = gmul(k, QG[j])
    return k
CV = [(u, a1, a2, a3) for u in range(4) for a1 in (0, 1) for a2 in (0, 1) for a3 in (0, 1)]
def redG(c, x): return ((c[0]+x[0]) % 4, c[1]^x[1], c[2]^x[2], c[3]^x[3])
SQ = {((x*x-y*y) % P, (2*x*y) % P) for x in range(P) for y in range(P)}
def gmask(k): return mask(((k[0]*a-k[1]*b) % P)*P + (k[0]*b+k[1]*a) % P for (a, b) in SQ)
def kpow(d):
    d = abs(d); k = 0; x = 1
    while x % d: x *= q2p; k += 1
    return k
def gkpow(d):
    n = d[0]*d[0] + d[1]*d[1]; k = 0; w = (1, 0)
    while True:
        z = gmul(w, (d[0], -d[1]))
        if z[0] % n == 0 and z[1] % n == 0: return k, (z[0]//n, z[1]//n)
        w = (w[0]*q2p, w[1]*q2p); k += 1
def lb(b): return "true" if b else "false"
def cvl(x): return f"({x[0]}, {lb(x[1])}, {lb(x[2])}, {lb(x[3])})"
def gz(z): return f"⟨{z[0]}, {z[1]}⟩"
L = [f"""/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.HardPrimes.CheckD2p
public import CongruentNumberCurves.RankV2.HardPrimes.P{p}.ClassLemma

/-!
# The class `d = {q2p}` of `E′ : Y² = X³ + 4·{p}²·X` (written by `gen_d2p.py`)

`N² = {q2p}·M⁴ + {q2p}·e⁴` has no solution with `M, e` coprime. `reduce` with `(r, s) = ({r}, {s})` and `m = 1` leaves
`t ∈ {{2, {q2p}}}`; each tangent of the cones `t·M² = q1`, `t·e² = q2` (rational) and
`t·M² + i·t·e² = ({r} + {s}i)(a + bi)²` (Gaussian) has its square classes by `classZ` / `classG`; the check
`CheckD2p.check2` modulo 64 is run by the kernel.
-/

@[expose] public section

namespace {NS}.D2p

open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.HardPrimes
"""]
# ---- reduce ----
texts, uses = [], []
for t0 in (1, 2, 4, p, 2*p, 4*p):
    for t in (t0, -t0):
        if t0 in (2, 2*p):
            br = "Or.inl" if t0 == 2 else "Or.inr"
            if t > 0:
                uses.append(f"  · exact ⟨a, b, hab, {br} ⟨(by linear_combination h1), (by linear_combination h2)⟩⟩")
            else:
                uses.append(f"  · exact ⟨b, -a, hab.symm.neg_right, {br} ⟨(by rw [q1_rot]; linear_combination -h1),\n"
                            f"      (by rw [q2_rot]; linear_combination -h2)⟩⟩")
        else:
            name, pp, text = gsd.case(p, q2p, r, s, 1, 1, t)
            texts.append(re.sub(r"(?<= )-(\d+)", r"(-\1)", text.replace("theorem case_", "theorem e_case_")))
            uses.append(f"  · exact (e_case_{name[5:]} a b M e (not_both_dvd (p := {pp}) (by norm_num) hab)\n"
                        f"      (not_both_dvd (p := {pp}) (by norm_num) hMe) (by linear_combination h1)\n"
                        f"      (by linear_combination h2)).elim")
L.append("""
/-! ## From the 12 cases of `reduce` to two -/

theorem q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring
""" + "".join(texts) + f"""
theorem reduce2p {{M e N : ℤ}} (hMe : IsCoprime M e)
    (hN : N * N = {q2p} * (M * M * (M * M)) + {q2p} * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((2 * M * M = q1 {SR} {SS} a b ∧ 2 * e * e = q2 {SR} {SS} a b) ∨
       ({q2p} * M * M = q1 {SR} {SS} a b ∧ {q2p} * e * e = q2 {SR} {SS} a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := {r}) (s := {s}) (m := 1) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 1) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := {4*p})
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 1 = {{1}} from by decide +kernel] at hGd
  rw [show Nat.divisors {4*p} = {{1, 2, 4, {p}, {2*p}, {4*p}}} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rw [hGd] at hGe
  push_cast at hGe
  subst hGe
  rcases htd' with hy | hy | hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
""" + "\n".join(uses) + "\n")
# ---- generic lemmas (per prime) ----
L.append(f"""
/-! ## The class lemma for one tangent -/

theorem even_of_coprime {{x y : ℤ}} (h : IsCoprime x y) : ¬((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) := by
  simpa using not_both_dvd Nat.prime_two h

/-- A rational tangent `T·S − c·R² = D·Q` with `Q = 0`: the square classes of `T` and `S` (or `T = R = 0`). -/
theorem zclass {{T S R c D Q det x1 y1 z1 x2 y2 z2 a b : ℤ}} {{k : ℕ}} {{KK : List (Int × Int × Nat × Nat)}}
    (hc : c ∈ cl_KL) (hc0 : c ≠ 0) (hid : D * Q = T * S - c * (R * R)) (hQ : Q = 0)
    (hk1 : KK.map (·.1) = cl_KL) (hk2 : ∀ q ∈ KK, q.2.1 = cl_red (c * q.1))
    (hdet : det ∣ {q2p} ^ k) (ha : det * a = x1 * T + y1 * S + z1 * R) (hb : det * b = x2 * T + y2 * S + z2 * R)
    (hab : IsCoprime a b) :
    (T = 0 ∧ R = 0) ∨ ∃ q ∈ KK, ∃ u v : Int, T = q.1 * u * u ∧ S = q.2.1 * v * v := by
  have hTS : T * S = c * (R * R) := by rw [hQ, mul_zero] at hid; linear_combination -hid
  by_cases hT : T = 0
  · left
    refine ⟨hT, ?_⟩
    rw [hT, zero_mul] at hTS
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTS.symm).resolve_left hc0)
  · right
    obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ hc hT hTS (cd_genZ hab hdet ⟨x1, y1, z1, ha⟩ ⟨x2, y2, z2, hb⟩)
    rw [← hk1, List.mem_map] at hκ
    obtain ⟨q, hq, rfl⟩ := hκ
    exact ⟨q, hq, u, v, hu, by rw [hv, hk2 q hq]⟩

theorem kg_ne : ∀ x : clCV, cl_kg x ≠ 0 := by decide +kernel

/-- A Gaussian tangent `T·S − c·R² = D·Q` with `Q = 0`: the square classes of `T` and `S` (or `T = R = 0`). -/
theorem gclass {{T S R c D Q det x1 y1 z1 x2 y2 z2 : GaussianInt}} {{cx : clCV}} {{k : ℕ}} {{M e : ℤ}}
    {{KK : List ((Int × Int) × (Int × Int) × Nat × Nat)}}
    (hc : cl_kg cx = c) (hid : D * Q = T * S - c * (R * R)) (hQ : Q = 0)
    (hkk : ∀ x : clCV, (((cl_kg x).re, (cl_kg x).im),
      ((cl_kg (cl_redG cx x)).re, (cl_kg (cl_redG cx x)).im)) ∈ KK.map (fun q => (q.1, q.2.1)))
    (hdet : det ∣ ({q2p} : GaussianInt) ^ k)
    (hM : det * M = x1 * T + y1 * S + z1 * R) (he : det * e = x2 * T + y2 * S + z2 * R)
    (hMe : IsCoprime M e) :
    (T.re = 0 ∧ T.im = 0 ∧ R.re = 0 ∧ R.im = 0) ∨
      ∃ q ∈ KK, ∃ x y z w : Int,
        T.re = q.1.1 * (x * x - y * y) - q.1.2 * (2 * x * y) ∧
        T.im = q.1.1 * (2 * x * y) + q.1.2 * (x * x - y * y) ∧
        S.re = q.2.1.1 * (z * z - w * w) - q.2.1.2 * (2 * z * w) ∧
        S.im = q.2.1.1 * (2 * z * w) + q.2.1.2 * (z * z - w * w) := by
  have hTS : T * S = cl_kg cx * (R * R) := by rw [hQ, mul_zero] at hid; rw [hc]; linear_combination -hid
  by_cases hT : T = 0
  · left
    rw [hT, zero_mul] at hTS
    have hR : R = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp hTS.symm).resolve_left (kg_ne cx))
    rw [hT, hR]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · right
    obtain ⟨x, γ, δ, hTx, hSx⟩ := classG hT hTS (cd_genGk hMe hdet ⟨x1, y1, z1, hM⟩ ⟨x2, y2, z2, he⟩)
    obtain ⟨t1, t2⟩ := g_sq hTx
    obtain ⟨s1, s2⟩ := g_sq hSx
    obtain ⟨q, hq, hq'⟩ := List.mem_map.mp (hkk x)
    have hq1 : q.1 = ((cl_kg x).re, (cl_kg x).im) := congrArg Prod.fst hq'
    have hq2 : q.2.1 = ((cl_kg (cl_redG cx x)).re, (cl_kg (cl_redG cx x)).im) := congrArg Prod.snd hq'
    refine ⟨q, hq, γ.re, γ.im, δ.re, δ.im, ?_⟩
    rw [hq1, hq2]
    exact ⟨t1, t2, s1, s2⟩

/-- The Gaussian value of a form. -/
def gv (F : GForm) (M e a b : Int) : GaussianInt := ⟨F.re M e a b, F.im M e a b⟩
""")
def rf(v, kind):
    return f"⟨{v[0]}, 0, {v[1]}, {v[2]}⟩" if kind == "A" else f"⟨0, {v[0]}, {v[1]}, {v[2]}⟩"
def gf(v): return f"⟨{v[0][0]}, {v[0][1]}, {v[1][0]}, {v[1][1]}, {v[2][0]}, {v[2][1]}⟩"
for t in (2, q2p):
    tg = J["cases"][str(t)]
    RN, GN = [], []
    for i, o in enumerate(tg):
        nm = f"g{t}_{i}"
        if o["kind"] in "AE":
            T, S, R, c, D, d, A = o["T"], o["S"], o["R"], o["c"], o["D"], o["det"], o["adj"]
            assert c in KL
            KK = [(k, red(c*k), sqmask(k), sqmask(red(c*k))) for k in KL]
            k = kpow(d); RN.append(nm)
            Qs = f"{t} * M * M - q1 {SR} {SS} a b" if o["kind"] == "A" else f"{t} * e * e - q2 {SR} {SS} a b"
            hq = "h1" if o["kind"] == "A" else "h2"
            L.append(f"""
/-- Tangent {i} of `t = {t}` (cone {o["kind"]}): `T·S − {c}·R² = {D}·Q`, `det = {d}`. -/
def {nm} : RTan := ⟨{rf(T, o["kind"])}, {rf(S, o["kind"])}, {rf(R, o["kind"])},
  [{", ".join(f"({a}, {b}, {m1}, {m2})" for a, b, m1, m2 in KK)}]⟩

theorem {nm}_km : kmOk 64 {nm}.KK = true := by decide +kernel

theorem {nm}_ok {{M e a b : ℤ}} (hab : IsCoprime a b) (h : {Qs.split(" - ")[0]} = {Qs.split(" - ")[1]}) :
    rtanOk {nm} M e a b = true :=
  rtanOk_of {nm}_km (zclass (c := {c}) (D := {D}) (det := {d}) (k := {k}) (by decide +kernel) (by norm_num)
    (by simp only [{nm}, RForm.ev, {'q1' if o['kind'] == 'A' else 'q2'}]; ring) (sub_eq_zero.mpr h) (by decide +kernel) (by decide +kernel)
    ⟨{q2p**k // d}, by norm_num⟩ (x1 := {A[1][0]}) (y1 := {A[1][1]}) (z1 := {A[1][2]})
    (x2 := {A[2][0]}) (y2 := {A[2][1]}) (z2 := {A[2][2]})
    (by simp only [{nm}, RForm.ev]; ring) (by simp only [{nm}, RForm.ev]; ring) hab)
""")
        else:
            T, S, R, c, cx, D, d, A = o["T"], o["S"], o["R"], tuple(o["c"]), tuple(o["cx"]), o["D"], tuple(o["det"]), o["adj"]
            assert kg(cx) == c
            KK = [(kg(x), kg(redG(cx, x)), gmask(kg(x)), gmask(kg(redG(cx, x)))) for x in CV]
            k, w = gkpow(d); GN.append(nm)
            L.append(f"""
/-- Gaussian tangent {i} of `t = {t}`: `T·S − ({c[0]} + {c[1]}i)·R² = {D}·Q`, `det = {d[0]} + {d[1]}i`. -/
def {nm} : GTan := ⟨{gf(T)}, {gf(S)}, {gf(R)},
  [{", ".join(f"(({a[0]}, {a[1]}), ({b[0]}, {b[1]}), {m1}, {m2})" for a, b, m1, m2 in KK)}]⟩

theorem {nm}_kg : kgOk {nm}.KK = true := by decide +kernel

theorem {nm}_kk : ∀ x : clCV, (((cl_kg x).re, (cl_kg x).im),
    ((cl_kg (cl_redG {cvl(cx)} x)).re, (cl_kg (cl_redG {cvl(cx)} x)).im)) ∈
      {nm}.KK.map (fun q => (q.1, q.2.1)) := by decide +kernel

theorem {nm}_ok {{M e a b : ℤ}} (hMe : IsCoprime M e) (h1 : {t} * M * M = q1 {SR} {SS} a b)
    (h2 : {t} * e * e = q2 {SR} {SS} a b) : gtanOk {nm} M e a b = true :=
  gtanOk_of {nm}_kg (gclass (T := gv {nm}.T M e a b) (S := gv {nm}.S M e a b) (R := gv {nm}.R M e a b)
    (cx := {cvl(cx)}) (c := {gz(c)}) (D := {D}) (Q := ⟨{t} * M * M - q1 {SR} {SS} a b, {t} * e * e - q2 {SR} {SS} a b⟩)
    (det := {gz(d)}) (k := {k})
    (by decide +kernel)
    (by apply Zsqrtd.ext <;> simp [{nm}, gv, GForm.re, GForm.im, q1, q2] <;> ring)
    (by rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl) {nm}_kk
    ⟨{gz(w)}, by decide +kernel⟩
    (x1 := {gz(A[0][0])}) (y1 := {gz(A[0][1])}) (z1 := {gz(A[0][2])})
    (x2 := {gz(A[1][0])}) (y2 := {gz(A[1][1])}) (z2 := {gz(A[1][2])})
    (by apply Zsqrtd.ext <;> simp [{nm}, gv, GForm.re, GForm.im] <;> ring)
    (by apply Zsqrtd.ext <;> simp [{nm}, gv, GForm.re, GForm.im] <;> ring) hMe)
""")
    def okl(names, call):
        if not names: return f"  intro g hg\n  simp [GL{t}] at hg"
        body = "\n".join(f"  · exact {n}_ok {call}" for n in names) if len(names) > 1 else f"  exact {names[0]}_ok {call}"
        return (f"  intro g hg\n  simp only [GL{t}, List.mem_cons, List.not_mem_nil, or_false] at hg\n"
                f"  rcases hg with {' | '.join(['rfl'] * len(names))}\n" + body)
    hr = {n: ("hab h1" if any(o["kind"] == "A" for o in [tg[int(n.split('_')[1])]]) else "hab h2") for n in RN}
    rbody = f"  intro g hg\n  simp [RL{t}] at hg" if not RN else (
        f"  intro g hg\n  simp only [RL{t}, List.mem_cons, List.not_mem_nil, or_false] at hg\n"
        f"  rcases hg with {' | '.join(['rfl'] * len(RN))}\n" +
        ("\n".join(f"  · exact {n}_ok {hr[n]}" for n in RN) if len(RN) > 1 else f"  exact {RN[0]}_ok {hr[RN[0]]}"))
    chk = "\n".join(f"theorem chk{t}_{k} : checkA2 {SR} {SS} {t} RL{t} GL{t} {k} = true := by decide +kernel\n" for k in range(64))
    chain = "".join(f"  (allBelow_succ (k := {k}) (f := checkA2 {SR} {SS} {t} RL{t} GL{t}) chk{t}_{k}\n" for k in range(63, -1, -1)) + f"  ((rfl : allBelow 0 (checkA2 {SR} {SS} {t} RL{t} GL{t}) = true))" + ")" * 64
    L.append(f"""
def RL{t} : List RTan := [{", ".join(RN)}]

def GL{t} : List GTan := [{", ".join(GN)}]

{chk}
theorem ck{t} : check2 {SR} {SS} {t} RL{t} GL{t} = true :=
{chain}

theorem RL{t}_ok {{M e a b : ℤ}} (hab : IsCoprime a b) (h1 : {t} * M * M = q1 {SR} {SS} a b)
    (h2 : {t} * e * e = q2 {SR} {SS} a b) : ∀ g ∈ RL{t}, rtanOk g M e a b = true := by
{rbody}

theorem GL{t}_ok {{M e a b : ℤ}} (hMe : IsCoprime M e) (h1 : {t} * M * M = q1 {SR} {SS} a b)
    (h2 : {t} * e * e = q2 {SR} {SS} a b) : ∀ g ∈ GL{t}, gtanOk g M e a b = true := by
{okl(GN, "hMe h1 h2")}
""")
L.append(f"""
/-! ## Assembly -/

/-- **The class `d = {q2p}`.** `N² = {q2p}·M⁴ + {q2p}·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart_d2p {{M e N : ℤ}} (hMe : IsCoprime M e)
    (hN : N * N = {q2p} * (M * M * (M * M)) + {q2p} * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, hcase⟩ := reduce2p hMe hN
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_tuple2 ck2 (even_of_coprime hab) (even_of_coprime hMe) h1 h2 (RL2_ok hab h1 h2)
      (GL2_ok hMe h1 h2)
  · exact no_tuple2 ck{q2p} (even_of_coprime hab) (even_of_coprime hMe) h1 h2 (RL{q2p}_ok hab h1 h2)
      (GL{q2p}_ok hMe h1 h2)

end {NS}.D2p
""")
out = "\n".join(L)
d = REPO + f"/CongruentNumberCurves/RankV2/HardPrimes/P{p}"; os.makedirs(d, exist_ok=True)
out = re.sub(r"t = \((-?\d+)\):", r"t = \1:", out)
open(d + "/ClassD2p.lean", "w").write(out)
print(d + "/ClassD2p.lean", len(out.splitlines()), "lines")
