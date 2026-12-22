"""Write CongruentNumberCurves/RankV2/ExactRankShift.lean: rank 0 for E_n by the 2-isogeny whose kernel is
(0, 0) on the translated model y^2 = x (x - n) (x - 2n) = x^3 - 3n x^2 + 2n^2 x (as for n = 2379).

Side A, y^2 = x^3 - 3n x^2 + 2n^2 x: the image is the four classes of the 2-torsion, 1, [2], [n], [2n]; the
negative classes are excluded at the real place (a <= 0 < b), every other positive class by its quartic
N^2 = c M^4 - 3n M^2 e^2 + (2n^2/c) e^4 modulo a prime power.
Side B, y^2 = x^3 + 6n x^2 + n^2 x: every class c != 1 is excluded by its quartic.
So the rank is 2 + 0 - 2 = 0. Nothing computed here is trusted: the kernel checks every quartic again.

usage: python3 gen_shift.py OUT.lean n1 n2 ...   (n squarefree, even, as 42 and 66)
"""
import sys


def primes_of(n):
    out, p = [], 2
    n = abs(n)
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def obstructed_mod(c, a, C, p, P):
    sq = {(x * x) % P for x in range(P)}
    for M in range(P):
        for e in range(P):
            if M % p == 0 and e % p == 0:
                continue
            if ((c * M ** 4 + a * M * M * e * e + C * e ** 4) % P) in sq:
                return False
    return True


def modulus(c, a, C, primes, lim=400):
    best = None
    for p in primes:
        P = p
        while P <= lim:
            if obstructed_mod(c, a, C, p, P):
                if best is None or P < best[0]:
                    best = (P, p)
                break
            P *= p
    assert best, (c, a, C)
    return best


def sqmask(P):
    m = 0
    for x in range(P):
        m |= 1 << ((x * x) % P)
    return m


def mask_value(cols, code):
    v = 1
    for i, c in enumerate(cols):
        if code >> i & 1:
            v *= c
    return v


def code_of(cols, value):
    for code in range(1 << len(cols)):
        if mask_value(cols, code) == value:
            return code
    raise ValueError(value)


def sqfree_part(x):
    s = -1 if x < 0 else 1
    x = abs(x)
    out, p = 1, 2
    while p * p <= x:
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        if e % 2:
            out *= p
        p += 1
    return s * out * x


def lit(x):
    return f"({x})" if x < 0 else str(x)


def ne_one(c):
    """Proof that the class of the integer c is not 1."""
    if c < 0:
        return "(class_ne_one_of_neg (by norm_num))"
    p = primes_of(c)[0]
    return f"(by exact_mod_cast class_ne_one (m := {c}) (p := {p}) (by norm_num) (by decide) (by norm_num))"


def curve(n):
    a, b = -3 * n, 2 * n * n
    a2, b2 = 6 * n, n * n
    PA = primes_of(2 * n)
    PB = primes_of(n)
    colsA = [-1] + PA
    colsB = [-1] + PB
    tors = sorted({0, code_of(colsA, 2), code_of(colsA, sqfree_part(n)), code_of(colsA, sqfree_part(2 * n))})
    squares = {}
    lines = []
    ns = f"ExactRankShift{n}"
    lines.append(f"""
/-! ## `n = {n}` -/

namespace {ns}

theorem primes_A : ∀ p ∈ {PA}, p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with {' | '.join(['rfl'] * len(PA))} <;> norm_num

theorem primes_B : ∀ p ∈ {PB}, p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with {' | '.join(['rfl'] * len(PB))} <;> norm_num
""")
    # the torsion points as Gen: (0,0) -> class b; (n,0); (2n,0)
    gens = []
    for X in (0, n, 2 * n):
        v = b if X == 0 else X
        d = sqfree_part(v)
        S2 = v // d
        S = int(round(S2 ** 0.5))
        assert S * S == S2
        gens.append(f"⟨{X}, 0, 1, {S}, {code_of(colsA, d)}⟩")
    lines.append(f"""/-- The 2-torsion of `y² = x³ {a:+} x² + {b} x`, in its classes. -/
def gensA : List Gen := [{', '.join(gens)}]

/-- The classes of the 2-torsion. -/
def torsCodes : Finset ℕ := {{{', '.join(map(str, tors))}}}
""")
    # side A exclusions
    caseA = []
    for code in range(1 << len(colsA)):
        if code in tors:
            caseA.append(f"    · exact ⟨{code}, by decide, rfl⟩")
            continue
        c = mask_value(colsA, code)
        if c < 0:
            caseA.append(f"""    · exfalso
      have hneg := maskQ_neg_of_odd {PA} primes_A (by norm_num : {code} % 2 = 1)
      have := LocalValuations.twoIsogenyImage_positive (by norm_num) (by norm_num) hq hneg.ne rfl
      linarith""")
            continue
        C = b // c
        P, p = modulus(c, a, C, PA)
        squares[P] = sqmask(P)
        caseA.append(f"""    · exfalso
      have h := not_mem_A (c := {c}) (C := {C}) (by norm_num) (by norm_num) {ne_one(c)}
        (class_ne_two (m := {2 * c}) (p := {primes_of(2 * c)[-1] if 2 * c % 4 else [q for q in primes_of(2 * c) if q != 2][0]}) (by norm_num) (by decide) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num : {p} ∣ {P}) s{P} (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact h hq""")
    caseB = []
    for code in range(1 << len(colsB)):
        if code == 0:
            caseB.append("    · simp [maskQ, columnsZ]")
            continue
        c = mask_value(colsB, code)
        C = b2 // c
        P, p = modulus(c, a2, C, PB)
        squares[P] = sqmask(P)
        caseB.append(f"""    · have h := not_mem_B (c := {c}) (C := {C}) (by norm_num) (by norm_num) {ne_one(c)}
        (by norm_num) (by norm_num) (by norm_num : {p} ∣ {P}) s{P} (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim""")
    sq_lines = "\n".join(f"    have s{P} : squaresIn {P} {m} = true := by decide +kernel" for P, m in sorted(squares.items()))
    ncodesA = 1 << len(colsA)
    lines.append(f"""theorem not_mem_A {{c C : ℤ}} {{P p S : ℕ}} (hc : c ≠ 0) (hcC : c * C = {b})
    (hns : rationalSquareClass (c : ℚ) ≠ 1) (h2 : rationalSquareClass (c : ℚ) ≠ rationalSquareClass 2)
    (hP : 0 < P) (hp : 1 < p) (hpP : p ∣ P)
    (hS : squaresIn P S = true) (hq : quartCheck P p c ({a}) C S = true) :
    rationalSquareClass (c : ℚ) ∉ twoIsogenyImage ({a} : ℚ) {b} := by
  have hb : rationalSquareClass (({b} : ℤ) : ℚ) = rationalSquareClass 2 := by
    rw [show ((({b} : ℤ)) : ℚ) = 2 * {n} ^ 2 by norm_num, rationalSquareClass_mul_square (by norm_num) (by norm_num)]
  have := not_mem_of_quart_b (a := {a}) hc hcC hns (hb ▸ h2)
    (fun M e N hMe h => no_quartic hP hp hpP hS hq hMe h)
  exact_mod_cast this

theorem not_mem_B {{c C : ℤ}} {{P p S : ℕ}} (hc : c ≠ 0) (hcC : c * C = {b2})
    (hns : rationalSquareClass (c : ℚ) ≠ 1) (hP : 0 < P) (hp : 1 < p) (hpP : p ∣ P)
    (hS : squaresIn P S = true) (hq : quartCheck P p c {a2} C S = true) :
    rationalSquareClass (c : ℚ) ∉ twoIsogenyImage ({a2} : ℚ) {b2} := by
  have := not_mem_of_quart (a := {a2}) hc hcC hns
    (by rw [show ((({b2} : ℤ)) : ℚ) = {n} ^ 2 by norm_num, rationalSquareClass_square])
    (fun M e N hMe h => no_quartic hP hp hpP hS hq hMe h)
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
theorem image_A :
    twoIsogenyImage ({a} : ℚ) {b} =
      (fun code => rationalSquareClass (maskQ (columnsZ {PA}) code)) '' torsCodes := by
  have : (twoTorsionModel ({a} : ℚ) {b}).IsElliptic := model_isElliptic (by norm_num) (by norm_num)
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨code, hc, rfl⟩ := image_mem_mask_pow primes_A (by decide) (aZ := {a})
      (bZ := {b}) (k := 4) (by norm_num) (by exact_mod_cast hq)
    norm_num at hc
{sq_lines}
    interval_cases code
{chr(10).join(caseA)}
  · rintro q ⟨code, hcode, rfl⟩
    have hall : ∀ g ∈ gensA, checkA ({a}) {b} (columnsZ {PA}) g = true := by
      rw [← List.all_eq_true]
      decide +kernel
    have hcov : ∀ c ∈ torsCodes, c = 0 ∨ ∃ g ∈ gensA, g.code = c := by decide +kernel
    rcases hcov code (Finset.mem_coe.mp hcode) with rfl | ⟨g, hg, rfl⟩
    · show rationalSquareClass (maskQ (columnsZ {PA}) 0) ∈ _
      rw [show maskQ (columnsZ {PA}) 0 = 1 by norm_num [maskQ, columnsZ], rationalSquareClass_one]
      exact ⟨0, rfl⟩
    · exact checkA_mem_image (by norm_num) (by norm_num) primes_A (hall g hg)

theorem image_card_A : Nat.card (twoIsogenyImage ({a} : ℚ) {b}) = 2 ^ 2 := by
  have hinj : Set.InjOn (fun code => rationalSquareClass (maskQ (columnsZ {PA}) code))
      (torsCodes : Set ℕ) :=
    (mask_class_injOn primes_A (by decide)).mono (fun c hc => by
      have : c ∈ torsCodes := Finset.mem_coe.mp hc
      simp only [torsCodes, Finset.mem_insert, Finset.mem_singleton] at this
      show c < {ncodesA}
      omega)
  rw [image_A, Nat.card_coe_set_eq, hinj.ncard_image, Set.ncard_coe_finset]
  decide

set_option maxHeartbeats 4000000 in
theorem image_B : twoIsogenyImage ({a2} : ℚ) {b2} = {{1}} := by
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨code, hc, rfl⟩ := image_mem_mask' primes_B (by decide) (aZ := {a2})
      (bZ := {b2}) (by norm_num) (by exact_mod_cast hq)
    norm_num at hc
{sq_lines}
    interval_cases code
{chr(10).join(caseB)}
  · rintro q rfl
    exact ⟨0, rfl⟩

theorem image_card_B : Nat.card (twoIsogenyImage ({a2} : ℚ) {b2}) = 2 ^ 0 := by
  rw [image_B]
  simp

/-- The model `y² = x³ {a:+} x² + {b} x` has rank 0. -/
theorem hasExactRank_A : HasExactRank (twoTorsionModel ({a} : ℚ) {b}) 0 := by
  have : (twoTorsionModel ({a} : ℚ) {b}).IsElliptic := model_isElliptic (by norm_num) (by norm_num)
  refine hasExactRank_of_twoIsogeny_image_cardinalities ({a}) {b} 0 2 0 ⟨image_card_A, ?_⟩ rfl
  rw [show (-2 * ({a} : ℚ)) = {a2} by norm_num, show (({a} : ℚ) ^ 2 - 4 * {b}) = {b2} by norm_num]
  exact image_card_B

/-- `x ↦ x − {n}` takes `E_{n}` to the model above. -/
def shift : VariableChange ℚ := ⟨1, -{n}, 0, 0⟩

theorem shift_E : shift • ((CongruentNumberCurves.E ({n} : ℚ)) : WeierstrassCurve ℚ) =
    twoTorsionModel ({a} : ℚ) {b} := by
  ext <;> simp [shift, twoTorsionModel, variableChange_def] <;> norm_num

end {ns}
""")
    final = f"""
theorem rank_E{n} : Module.rank ℤ (E ({n} : ℚ)).Point = 0 := by
  have : ((E ({n} : ℚ)) : WeierstrassCurve ℚ).IsElliptic :=
    (model_isElliptic (by norm_num) (by norm_num) : (model 0 (-({n} : ℚ) ^ 2)).IsElliptic)
  have e := (WeierstrassCurve.Affine.Point.equivOfEq RankV2.ExactRankShift.{ns}.shift_E).symm.trans
    (WeierstrassCurve.Affine.Point.equivVariableChange _ _)
  have h := (hasExactRank_iff_of_addEquiv e 0).mp RankV2.ExactRankShift.{ns}.hasExactRank_A
  unfold HasExactRank rationalRank at h
  exact_mod_cast h
"""
    return "".join(lines), final


HEADER = """/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.ExactRank2379

/-! # Rank 0 by the other 2-isogeny

Generated by `scripts/gen_shift.py`. For these `n` the local conditions of the 2-isogeny with kernel `(0, 0)`
leave the bound 2. The translation `x ↦ x − n` takes `E_n` to `y² = x (x − n) (x − 2n)`, and the 2-isogeny with
kernel `(0, 0)` there gives the bound 0:

* on this side the image is the four classes of the 2-torsion: the negative classes are excluded at the real
  place, every other class by its quartic `N² = c M⁴ − 3n M² e² + (2n²/c) e⁴` modulo a prime power;
* on the other side, `y² = x³ + 6n x² + n² x`, every class `c ≠ 1` is excluded by its quartic.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.ExactRankShift

open RankCertificates CongruentNumberCurves.RankV2 CongruentNumberCurves.RankV2.ExactRankSha
open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.ExactRank2379 WeierstrassCurve

/-- As `image_mem_mask'`, with any power of the product: for even `n` the coefficient `2n²` of the
translated model does not divide the square of the product of its primes, but it divides the fourth power. -/
theorem image_mem_mask_pow {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) (hnd : P.Nodup) {aZ bZ : ℤ} {k : ℕ}
    (hbd : bZ ∣ ((P.prod : ℕ) : ℤ) ^ k) {q : RationalSquareClasses}
    (hq : q ∈ twoIsogenyImage (aZ : ℚ) (bZ : ℚ)) :
    ∃ code < 2 ^ (P.length + 1), q = rationalSquareClass (maskQ (columnsZ P) code) := by
  have hsupp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ bZ → p ∈ Set.range (primesOf P) := by
    intro p hp hd
    have h1 : (p : ℤ) ∣ ((P.prod : ℕ) : ℤ) ^ k := hd.trans hbd
    have h2 : p ∣ P.prod ^ k := by exact_mod_cast h1
    exact mem_range_primesOf (mem_of_dvd_prod hP hp (hp.dvd_of_dvd_pow h2))
  obtain ⟨v, hv⟩ := integral_twoIsogenyImage_mem_signedPrime_range aZ bZ (primesOf P)
    (primesOf_prime hP) (primesOf_injective hnd) hsupp hq
  obtain ⟨⟨code, hc⟩, rfl⟩ := (Binary.codeVector_bijective (P.length + 1)).2 v
  refine ⟨code, hc, ?_⟩
  change squareClassLinearMap _ (Binary.vector _ code) = _ at hv
  rw [squareClassLinearMap_vector P hP code] at hv
  exact (Additive.ofMul.injective hv).symm

/-- As `not_mem_of_quart`, when the class of `b` is not 1: the class `[c]` must then also differ from `[b]`. -/
theorem not_mem_of_quart_b {a b c C : ℤ} (hc : c ≠ 0) (hcC : c * C = b)
    (hns : rationalSquareClass (c : ℚ) ≠ 1) (hnb : rationalSquareClass (c : ℚ) ≠ rationalSquareClass (b : ℚ))
    (hq : ∀ M e N : ℤ, IsCoprime M e → N * N = quart c a C M e → False) :
    rationalSquareClass (c : ℚ) ∉ twoIsogenyImage (a : ℚ) (b : ℚ) := by
  rintro ⟨P, hP⟩
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  rcases class_cases P with h | h | ⟨x, y, hx, hcur, h⟩ <;> rw [h] at hP
  · exact hns hP.symm
  · exact hnb hP.symm
  · have h1 : rationalSquareClass (x * c) = 1 := by
      rw [rationalSquareClass_mul hx hc0, hP, rationalSquareClass_mul_self]
    obtain ⟨r, hr0, hr⟩ := (rationalSquareClass_eq_one_iff (mul_ne_zero hx hc0)).mp h1
    have hxs : x = c * (r / c) ^ 2 := by
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hc0)]
      linear_combination (c : ℚ) * hr
    obtain ⟨M, e, N, hMe, hN⟩ := quartic_of_point' hc hcC (div_ne_zero hr0 hc0) hxs hcur
    exact hq M e N hMe hN

/-- `[c] ≠ [2]` when some prime occurs exactly once in `m = 2c`. -/
theorem class_ne_two {c : ℤ} {m p : ℕ} (hp : p.Prime) (h : exactlyOnce m p = true) (hm : m ≠ 0)
    (hcm : (m : ℤ) = 2 * c) : rationalSquareClass (c : ℚ) ≠ rationalSquareClass 2 := by
  intro e
  apply class_ne_one hp h hm
  have hmq : (m : ℚ) = (c : ℚ) * 2 := by
    have : ((m : ℤ) : ℚ) = ((2 * c : ℤ) : ℚ) := by rw [hcm]
    push_cast at this
    linarith
  have hc0 : (c : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmq
    exact hm (by exact_mod_cast hmq)
  rw [hmq, rationalSquareClass_mul hc0 two_ne_zero, e, rationalSquareClass_mul_self]
"""


def main():
    out = sys.argv[1]
    bodies, finals = [], []
    for n in [int(x) for x in sys.argv[2:]]:
        body, final = curve(n)
        bodies.append(body)
        finals.append(final)
    text = (HEADER + "".join(bodies) + "\nend CongruentNumberCurves.RankV2.ExactRankShift\n\n"
            + "namespace CongruentNumberCurves\n\nopen RankCertificates RankCertificates.Normalization\n"
            + "".join(finals) + "\nend CongruentNumberCurves\n")
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print("written", out)


if __name__ == "__main__":
    main()
