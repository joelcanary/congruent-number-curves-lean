"""Writes HardPrimes/P<p>/ClassD2.lean (class d = 2, on CheckD2) from data/d2_<p>.json. Usage: python gen_d2.py p [B]
(B: bases per kernel block; 16 was used)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.normpath(os.path.join(HERE, "..", "..")); DATA = os.path.join(HERE, "data")
import sys, json, os, re
from math import gcd, isqrt
sys.path.insert(0, os.path.join(REPO, "scripts")); import gen_second_descent as gsd
p = int(sys.argv[1]); BK = int(sys.argv[2]) if len(sys.argv) > 2 else 8
J = json.load(open(DATA + f"/d2_{p}.json"))
QX = J["QX"]
rp, sp_, jj = J["rp"], J["sp"], J["j"]; P2 = p*p; q2p = 2*p*(QX or 1)
NS = f"CongruentNumberCurves.RankV2.HardPrimes.P{p}"
KL = [1, -1, 2, -2, p, -p, 2*p, -2*p]
if QX: KL = KL + [QX*k for k in KL]
def sqz(x): return (2 if x % 4 == 0 else 1) * (p if x % (p*p) == 0 else 1) * (QX if QX and x % (QX*QX) == 0 else 1)
def red(x): return x // (sqz(x)**2)
def gmul(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
U = [(1, 0), (0, 1), (-1, 0), (0, -1)]; QG = [(1, 1), (rp, sp_), (rp, -sp_)]
import itertools
def rep(n):
    for x in range(1, int(n**.5)+1):
        y2 = n - x*x; y = int(round(y2**.5))
        if y*y == y2 and y > 0 and x % 2 == 1 and y % 2 == 0: return (x, y)
if QX:
    qr_, qs_ = rep(QX); QG = QG + [(qr_, qs_), (qr_, -qs_)]
NB = len(QG)
def kg(x):
    k = U[x[0]]
    for i in range(NB):
        if x[1+i]: k = gmul(k, QG[i])
    return k
CV = [(u,) + b for u in range(4) for b in itertools.product((0, 1), repeat=NB)]
def redG(c, x): return ((c[0]+x[0]) % 4,) + tuple(a ^ b for a, b in zip(c[1:], x[1:]))
QR = {w*w % p for w in range(1, p)}
qrm = sum(1 << x for x in QR)
def code(x):
    x %= P2
    if x == 0: return 4
    if x % p == 0: return 3 if (x//p) % p in QR else 2
    return 1 if x % p in QR else 0
def flipc(c): return 4 if c == 4 else (c+1 if c % 2 == 0 else c-1)
def sgz(z, s): return z[0] + s*jj*z[1]
def idx(l):
    a = 0
    for c in l: a = a*4 + c
    return a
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
def cvl(x): return "(" + ", ".join([str(x[0])] + [lb(b) for b in x[1:]]) + ")"
def gz(z): return f"⟨{z[0]}, {z[1]}⟩"
def tv(v): return f"({v[0]}, {v[1]}, {v[2]})"
def gf(v): return f"⟨{v[0][0]}, {v[0][1]}, {v[1][0]}, {v[1][1]}, {v[2][0]}, {v[2][1]}⟩"
def P(x): return f"({x})" if x < 0 else str(x)
WB = p.bit_length()
_sq = {}
for r in range(1, p):
    _sq.setdefault(r*r % p, r)
sqT = sum((_sq[x] if (qrm >> x) & 1 else 0) << (WB*x) for x in range(p))
assert all(((qrm >> x) & 1) == (x in _sq) for x in range(p))
invT = sum((pow(x, -1, p) if x else 0) << (WB*x) for x in range(p))
CLM = "ClassLemmaQ" if QX else "ClassLemma"
OPQ = f" {NS}.Q" if QX else ""
L = [f"""/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.HardPrimes.CheckD2
public import CongruentNumberCurves.RankV2.HardPrimes.P{p}.{CLM}

/-!
# The class `d = 2` of `E′ : Y² = X³ + 4·{p}²·X` (written by `gen_d2.py`)

`N² = 2·M⁴ + 2·{p}²·e⁴` has no solution with `M, e` coprime. `reduce` with `(r, s) = (1, 1)` and `m = {p}` leaves the
cases A `(t₁, t₂) = (-1, -{p})` and B `(-{p}, -1)`. In each case a rational tangent of `t₁·M² = q1` and a Gaussian
tangent of `t₁·M² + i·t₂·e² = (1 + i)(a + bi)²` give square classes (`classZ`, `classG`); their degenerate points are
excluded by hand, and `CheckD2.no_point2` refutes the rest modulo `{p}²` with the kernel check `chkBase`.
-/

@[expose] public section

namespace {NS}.D2

open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.HardPrimes{OPQ}

/-- The squares modulo `{p}`. -/
def qrm : Nat := {qrm}

theorem qrMul : qrMulOk {p} qrm = true := by decide +kernel

theorem qrSq : qrSqOk {p} qrm = true := by decide +kernel

/-- `jj² ≡ -1 (mod {p}²)`, `{rp} + {sp_}·jj ≡ 0 (mod {p})`. -/
def jj : Int := {jj}

theorem hj : ((({p} * {p} : Nat)) : Int) ∣ jj * jj + 1 := ⟨{(jj*jj+1)//P2}, by norm_num [jj]⟩

theorem kg_ne : ∀ x : clCV, cl_kg x ≠ 0 := by decide +kernel

/-- The Gaussian value of a form. -/
def gv (F : GForm) (M e a b : Int) : GaussianInt := ⟨F.re M e a b, F.im M e a b⟩

/-- Field width of the tables. -/
def W : Nat := {WB}

/-- A square root modulo `{p}` of every nonzero square, in fields of `W` bits. -/
def sqT : Nat := {sqT}

theorem sqT_ok : sqTabOk {p} qrm sqT W = true := by decide +kernel

/-- The inverse modulo `{p}` of every nonzero residue, in fields of `W` bits. -/
def invT : Nat := {invT}

theorem invT_ok : invOk {p} invT W = true := by decide +kernel
"""]
# ---- reduce ----
texts, uses = [], []
for G in (1, p):
    for t0 in (1, 2, 4):
        for t in (t0, -t0):
            br = "Or.inl" if G == 1 else "Or.inr"
            if t0 == 1:
                if t > 0:
                    uses.append(f"  · exact ⟨b, -a, hab.symm.neg_right, {br} ⟨by rw [q1_rot]; linear_combination -h1,\n"
                                f"      by rw [q2_rot]; linear_combination -h2⟩⟩")
                else:
                    uses.append(f"  · exact ⟨a, b, hab, {br} ⟨by linear_combination h1, by linear_combination h2⟩⟩")
            else:
                name, pp, text = gsd.case(p, 2, 1, 1, p, G, t)
                texts.append(re.sub(r"(?<= )-(\d+)", r"(-\1)", text.replace("theorem case_", "theorem e_case_")))
                uses.append(f"  · exact (e_case_{name[5:]} a b M e (not_both_dvd (p := {pp}) (by norm_num) hab)\n"
                            f"      (not_both_dvd (p := {pp}) (by norm_num) hMe) (by linear_combination h1)\n"
                            f"      (by linear_combination h2)).elim")
L.append("""
/-! ## From the 12 cases of `reduce` to two -/

theorem q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring
""" + "".join(texts) + f"""
theorem reduce2 {{M e N : ℤ}} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * ({p} * {p}) * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 1 1 a b ∧ -{p} * e * e = q2 1 1 a b) ∨
       (-1 * M * M = {p} * q1 1 1 a b ∧ -{p} * e * e = {p} * q2 1 1 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 1) (s := 1) (m := {p}) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := {p}) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 4)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors {p} = {{1, {p}}} from by decide +kernel] at hGd
  rw [show Nat.divisors 4 = {{1, 2, 4}} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
""" + "\n".join(uses) + "\n")
# ---- cases ----
for X in ("A", "B"):
    C = J["cases"][X]; t1, t2 = C["t1"], C["t2"]; tA, tG = C["tA"], C["tG"]
    assert not C["vivas"]
    sw = (t2 % p == 0)
    cA = tA["c"]; assert cA in KL
    cx = tuple(tG["cx"]); cG = tuple(tG["c"]); assert kg(cx) == cG
    pats = set()
    for k in KL:
        for x in CV:
            g, g2 = kg(x), kg(redG(cx, x))
            e = [code(k), code(red(cA*k)), code(sgz(g, 1)), code(sgz(g, -1)), code(sgz(g2, 1)), code(sgz(g2, -1))]
            assert all(c < 4 for c in e)
            pats.add(idx(e)); pats.add(idx([flipc(c) for c in e]))
    EM = sum(1 << i for i in pats)
    TA, SA, RA = tA["T"], tA["S"], tA["R"]
    TG, SG, RG = tG["T"], tG["S"], tG["R"]
    A_, B_, fl = tA["deg"]; assert fl, "degenerado sin fallo"
    assert tG["deg"] == "rango 4", tG["deg"]
    c1 = RA[0]*TA[1] - TA[0]*RA[1]; c2 = RA[0]*TA[2] - TA[0]*RA[2]; g = gcd(c1, c2); assert g and A_ == -c2//g and B_ == c1//g
    nA = A_*A_ - B_*B_ - 2*A_*B_; nE = A_*A_ - B_*B_ + 2*A_*B_
    var, why = fl[0]; V = "M" if var == "M" else "e"; tt, nn = (t1, nA) if var == "M" else (t2, nE); ek = "e1" if var == "M" else "e2"
    if why == "div":
        assert nn % tt
        fail = f"    have := {ek}\n    generalize {V} * {V} = X at this\n    omega"
    else:
        n = nn // tt; assert n == why and nn % tt == 0
        if n < 0: fail = f"    nlinarith [mul_self_nonneg {V}, {ek}]"
        else:
            k = isqrt(n); assert k*k < n
            fail = (f"    have hX : {V} * {V} = {n} := by\n      have := {ek}\n      generalize {V} * {V} = X at this ⊢\n      omega\n"
                    f"    exact not_sq (k := {k}) (by norm_num) (by norm_num) (by norm_num) hX")
    dA, AdA = tA["det"], tA["adj"]; kA = kpow(dA)
    dG, AdG = tuple(tG["det"]), tG["adj"]; kG, wG = gkpow(dG)
    nb = -(-(p+1) // BK)
    blks = "\n".join(f"theorem blk{X}_{m} : allBelow {BK} (fun k => chkBase {p} qrm jj sqT invT W C{X} ({BK} * {m} + k)) = true := by\n  decide +kernel\n" for m in range(nb))
    smp = f"simp only [C{X}, R{X}, lin]"; gsmp = f"apply Zsqrtd.ext <;> simp [C{X}, RG{X}, gv, GForm.re, GForm.im] <;> ring"
    L.append(f"""
/-! ## Case {X}: `{t1}·M² = q1(1, 1, a, b)`, `{t2}·e² = q2(1, 1, a, b)` -/

/-- The data of case {X}: rational tangent `T·S − {cA}·R² = {tA["D"]}·Q` (det {dA}), Gaussian tangent
`T·S − ({cG[0]} + {cG[1]}i)·R² = {tG["D"]}·Q` (det {dG[0]} + {dG[1]}i), and the {len(pats)} allowed patterns. -/
def C{X} : D2C := ⟨{t1}, {t2}, {lb(sw)}, {tv(TA)}, {tv(SA)}, {gf(TG)}, {gf(SG)},
  {EM}⟩

def R{X} : Int × Int × Int := {tv(RA)}

def RG{X} : GForm := {gf(RG)}

theorem tab{X} : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern {p} qrm jj f κ (cl_red ({cA} * κ)) (cl_kg x) (cl_kg (cl_redG {cvl(cx)} x)), c < 4) ∧
      bit C{X}.EM (idx (pattern {p} qrm jj f κ (cl_red ({cA} * κ)) (cl_kg x) (cl_kg (cl_redG {cvl(cx)} x))) 0) =
        true := by
  decide +kernel

{blks}
theorem chk{X} : ∀ i < {p} + 1, chkBase {p} qrm jj sqT invT W C{X} i = true :=
  all_of_blocks (B := {BK}) (n := {nb}) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [{", ".join(f"blk{X}_{m}" for m in range(nb))}])

theorem case{X} {{a b M e : ℤ}} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : {t1} * M * M = q1 1 1 a b)
    (h2 : {t2} * e * e = q2 1 1 a b) : False := by
  have hidA : ({tA["D"]} : ℤ) * ({t1} * M * M - q1 1 1 a b) =
      lin C{X}.TA M a b * lin C{X}.SA M a b - {P(cA)} * (lin R{X} M a b * lin R{X} M a b) := by
    simp only [C{X}, R{X}, lin, q1]; ring
  have hTSA : lin C{X}.TA M a b * lin C{X}.SA M a b = {P(cA)} * (lin R{X} M a b * lin R{X} M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : ({tG["D"]} : GaussianInt) * ⟨{t1} * M * M - q1 1 1 a b, {t2} * e * e - q2 1 1 a b⟩ =
      gv C{X}.TG M e a b * gv C{X}.SG M e a b - {gz(cG)} * (gv RG{X} M e a b * gv RG{X} M e a b) := by
    apply Zsqrtd.ext <;> simp [C{X}, RG{X}, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv C{X}.TG M e a b * gv C{X}.SG M e a b =
      cl_kg {cvl(cx)} * (gv RG{X} M e a b * gv RG{X} M e a b) := by
    have hQ : (⟨{t1} * M * M - q1 1 1 a b, {t2} * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
      rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl
    rw [hQ, mul_zero] at hidG
    rw [show cl_kg {cvl(cx)} = {gz(cG)} by decide +kernel]
    linear_combination -hidG
  by_cases hT0 : lin C{X}.TA M a b = 0
  · -- `T = 0` forces `R = 0`: the point is `±({A_}, {B_})`, where an equation fails
    have hR : lin R{X} M a b = 0 := by
      rw [hT0, zero_mul] at hTSA
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSA.symm).resolve_left (by norm_num))
    {smp} at hT0 hR
    have hl : ({B_} : ℤ) * a = {P(A_)} * b := mul_left_cancel₀ (show ({g} : ℤ) ≠ 0 by norm_num)
      (by linear_combination {P(RA[0])} * hT0 - {P(TA[0])} * hR)
    obtain ⟨haa, hbb, hab'⟩ := line_pt hab (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) hl
    have e1 : ({t1} : ℤ) * (M * M) = {nA} := by
      unfold q1 at h1; linear_combination h1 + haa - hbb - 2 * hab'
    have e2 : ({t2} : ℤ) * (e * e) = {nE} := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
{fail}
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := {cA}) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := {kA}) (D := {dA}) hab ⟨{q2p**kA // dA}, by norm_num⟩
      ⟨{AdA[1][0]}, {AdA[1][1]}, {AdA[1][2]}, by {smp}; ring⟩ ⟨{AdA[2][0]}, {AdA[2][1]}, {AdA[2][2]}, by {smp}; ring⟩)
  by_cases hG0 : gv C{X}.TG M e a b = 0
  · -- `T = 0` forces `R = 0`: four independent linear equations, so `M = e = 0`
    have hR : gv RG{X} M e a b = 0 := by
      rw [hG0, zero_mul] at hTSG
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSG.symm).resolve_left (kg_ne _))
    have e1 := congrArg Zsqrtd.re hG0
    have e2 := congrArg Zsqrtd.im hG0
    have e3 := congrArg Zsqrtd.re hR
    have e4 := congrArg Zsqrtd.im hR
    simp [C{X}, RG{X}, gv, GForm.re, GForm.im] at e1 e2 e3 e4
    exact coprime_zero hMe (by linarith) (by linarith)
  obtain ⟨x, γ, δ, hγ, hδ⟩ := classG hG0 hTSG
    (cd_genGk (k := {kG}) (D := {gz(dG)}) hMe ⟨{gz(wG)}, by decide +kernel⟩
      ⟨{gz(AdG[0][0])}, {gz(AdG[0][1])}, {gz(AdG[0][2])}, by {gsmp}⟩
      ⟨{gz(AdG[1][0])}, {gz(AdG[1][1])}, {gz(AdG[1][2])}, by {gsmp}⟩)
  exact no_point2 (p := {p}) (qrm := qrm) (j := jj) (C := C{X}) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chk{X}
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tab{X} κ hκ x)
""")
L.append(f"""
/-! ## Assembly -/

/-- **The class `d = 2`.** `N² = 2·M⁴ + 2·{p}²·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart_d2 {{M e N : ℤ}} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * ({p} * {p}) * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := reduce2 hMe hN
  · exact caseA hab hMe h1 h2
  · have hpz : Prime ({p} : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have hM : ({p} : ℤ) ∣ M := by
      have : ({p} : ℤ) ∣ M * M := ⟨-q1 1 1 a b, by linear_combination -h1⟩
      exact (hpz.dvd_mul.mp this).elim id id
    obtain ⟨M', rfl⟩ := hM
    have h1' : -{p} * M' * M' = q1 1 1 a b :=
      mul_left_cancel₀ (show ({p} : ℤ) ≠ 0 by norm_num) (by linear_combination h1)
    have h2' : -1 * e * e = q2 1 1 a b :=
      mul_left_cancel₀ (show ({p} : ℤ) ≠ 0 by norm_num) (by linear_combination h2)
    exact caseB hab hMe.of_mul_left_right h1' h2'

end {NS}.D2
""")
out = "\n".join(L)
d = REPO + f"/CongruentNumberCurves/RankV2/HardPrimes/P{p}"
open(d + "/ClassD2.lean", "w").write(out)
print(d + "/ClassD2.lean", len(out.splitlines()), "lines")
