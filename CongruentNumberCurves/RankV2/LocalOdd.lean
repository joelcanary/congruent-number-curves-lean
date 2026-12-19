/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import RankCertificates.LocalCharacterRows

/-!
# Local conditions at an odd prime for `y² = x³ + b x` with `v_p(b) = 2`

The congruent-number curve `E_n : y² = x³ - n² x` and its two-isogenous partner
`E'_n : y² = x³ + 4 n² x` both have this shape at every odd prime `p ∥ n`.
The two-isogeny descent library (`RankCertificates`, after P. M. Aronow) covers
primes with `v_p(b) = 1`; here we treat `v_p(b) = 2`.

For a rational point `(x, y)` with `x ≠ 0` there are three cases:
* `v_p(x) ≤ 0`: the cubic term dominates and `x` is a `p`-adic square approximation;
* `v_p(x) ≥ 2`: the linear term dominates and `b x` is one;
* `v_p(x) = 1`: then `x² + b` has odd valuation at least `3`, so the residue of `x`
  squared is the residue of `-b` (`residue_sq_of_valuation_one`).

From these we get one linear functional on rational square classes that vanishes on
the whole image of the two-isogeny descent map, as the rank certificates need.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2

open RankCertificates RankCertificates.LocalDescent RankCertificates.LocalValuations

variable {p : ℕ} [Fact p.Prime]

/-- At a prime of valuation one the residue of `x` squared is the residue of `-b`. -/
theorem residue_sq_of_valuation_one {b x y : ℚ} (hb : padicValRat p b = 2)
    (hx : x ≠ 0) (hv : padicValRat p x = 1) (h : OnCurve 0 b x y) :
    unitResidue p x ^ 2 = unitResidue p (-b) := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hxx : padicValRat p (x ^ 2) = 2 := by
    rw [padicValRat.pow x, hv]
    norm_num
  have hsq : unitResidue p (x ^ 2) = unitResidue p x ^ 2 := by
    rw [pow_two, pow_two, unitResidue_mul p hx hx]
  by_cases ht : x ^ 2 + b = 0
  · have hnb : -b = x ^ 2 := by linear_combination -ht
    rw [hnb, hsq]
  · have hy : y ^ 2 = x * (x ^ 2 + b) := by
      unfold OnCurve at h
      rw [h]
      ring
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0] at hy
      rcases mul_eq_zero.mp hy.symm with h1 | h1
      · exact hx h1
      · exact ht h1
    have hval : padicValRat p (y ^ 2) = 1 + padicValRat p (x ^ 2 + b) := by
      rw [hy, padicValRat.mul hx ht, hv]
    have heven : Even (padicValRat p (y ^ 2)) := by
      rw [padicValRat.pow y]
      exact ⟨padicValRat p y, by push_cast; ring⟩
    have hge : 2 ≤ padicValRat p (x ^ 2 + b) := by
      have hmin := padicValRat.min_le_padicValRat_add (p := p) ht
      rw [hxx, hb, min_self] at hmin
      exact hmin
    have hgt : 2 < padicValRat p (x ^ 2 + b) := by
      rcases hge.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        rw [← h1] at hval
        rw [hval] at heven
        norm_num at heven
    have hv2 : padicValRat p (x ^ 2) = padicValRat p (-b) := by
      rw [padicValRat.neg, hb, hxx]
    have hclose : x ^ 2 - -b = 0 ∨ padicValRat p (x ^ 2) < padicValRat p (x ^ 2 - -b) := by
      right
      rw [show x ^ 2 - -b = x ^ 2 + b by ring, hxx]
      exact hgt
    rw [← hsq]
    exact unitResidue_eq_of_close p hx2 (neg_ne_zero.mpr hb0) hv2 hclose

/-- The character relation at one point, from the three valuation cases. -/
theorem unitCharacter_point {b x y : ℚ} (c : ℤ) (hb : padicValRat p b = 2)
    (hbchar : unitCharacter p b = 1)
    (hc : ∀ x : ℚ, x ≠ 0 → padicValRat p x = 1 →
      unitResidue p x ^ 2 = unitResidue p (-b) → unitCharacter p x = c)
    (hx : x ≠ 0) (h : OnCurve 0 b x y) :
    unitCharacter p x = c ^ (padicValRat p x % 2).toNat := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  rcases lt_trichotomy (padicValRat p x) 1 with hlt | heq | hgt
  · -- the cubic term dominates
    have hsa : SquareApproximation p x :=
      cubic_term_square_approximation hx (Or.inl rfl) (Or.inr (by rw [hb]; omega)) h
    obtain ⟨k, hk⟩ := square_approximation_even_valuation hx hsa
    have hmod : padicValRat p x % 2 = 0 := by omega
    rw [hmod, Int.toNat_zero, pow_zero]
    exact squareApproximation_unitCharacter_eq_one p hx hsa
  · rw [heq]
    norm_num
    exact hc x hx heq (residue_sq_of_valuation_one hb hx heq h)
  · -- the linear term dominates
    have hsa : SquareApproximation p (b * x) :=
      linear_term_square_approximation hb0 hx (by rw [hb]; omega) (Or.inl rfl) h
    have hbx : b * x ≠ 0 := mul_ne_zero hb0 hx
    obtain ⟨k, hk⟩ := square_approximation_even_valuation hbx hsa
    rw [padicValRat.mul hb0 hx, hb] at hk
    have hmod : padicValRat p x % 2 = 0 := by omega
    rw [hmod, Int.toNat_zero, pow_zero]
    have h1 := squareApproximation_unitCharacter_eq_one p hbx hsa
    rw [unitCharacter_mul p hb0 hx, hbchar, one_mul] at h1
    exact h1

/-- The functional `χ_p + c · v_p` vanishes on the whole descent image. -/
theorem characterValuation_image {b : ℚ} (c : ℤ) (hb : padicValRat p b = 2)
    (hbchar : unitCharacter p b = 1)
    (hc : ∀ x : ℚ, x ≠ 0 → padicValRat p x = 1 →
      unitResidue p x ^ 2 = unitResidue p (-b) → unitCharacter p x = c)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 b) :
    characterValuationLinear p (quadraticCharacterBit c) (Additive.ofMul q) = 0 := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  obtain ⟨P, rfl⟩ := hq
  cases P with
  | zero =>
    change characterValuationLinear p _ (Additive.ofMul 1) = 0
    rw [← rationalSquareClass_one]
    apply characterValuationLinear_representative_eq_zero p c one_ne_zero
    have h1 := unitCharacter_square p (x := (1 : ℚ)) one_ne_zero
    rw [one_pow] at h1
    rw [h1, padicValRat.one]
    norm_num
  | some x y hP =>
    by_cases hx : x = 0
    · simp only [twoIsogenyClass, hx, ite_true]
      apply characterValuationLinear_representative_eq_zero p c hb0
      rw [hbchar, hb]
      norm_num
    · simp only [twoIsogenyClass, hx, ite_false]
      apply characterValuationLinear_representative_eq_zero p c hx
      exact unitCharacter_point c hb hbchar hc hx ((onCurve_iff_equation _ _ _ _).mpr hP.1)

/-- When no point has `v_p(x) = 1`, the valuation parity vanishes on the image. -/
theorem valuationParity_image {b : ℚ} (hb : padicValRat p b = 2)
    (hno : ∀ x : ℚ, x ≠ 0 → padicValRat p x = 1 →
      unitResidue p x ^ 2 = unitResidue p (-b) → False)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 b) :
    valuationParityLinear p (Additive.ofMul q) = 0 := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  apply primeParity_zero_of_evenValuationClass (Fact.out : p.Prime) q
  obtain ⟨P, rfl⟩ := hq
  cases P with
  | zero =>
    change EvenValuationClass p 1
    rw [← rationalSquareClass_one]
    exact evenValuationClass_of_representative one_ne_zero (by rw [padicValRat.one]; exact ⟨0, rfl⟩)
  | some x y hP =>
    by_cases hx : x = 0
    · simp only [twoIsogenyClass, hx, ite_true]
      exact evenValuationClass_of_representative hb0 (by rw [hb]; exact even_two)
    · simp only [twoIsogenyClass, hx, ite_false]
      have h : OnCurve 0 b x y := (onCurve_iff_equation _ _ _ _).mpr hP.1
      apply evenValuationClass_of_representative hx
      rcases lt_trichotomy (padicValRat p x) 1 with hlt | heq | hgt
      · exact square_approximation_even_valuation hx
          (cubic_term_square_approximation hx (Or.inl rfl) (Or.inr (by rw [hb]; omega)) h)
      · exact (hno x hx heq (residue_sq_of_valuation_one hb hx heq h)).elim
      · obtain ⟨k, hk⟩ := square_approximation_even_valuation (mul_ne_zero hb0 hx)
          (linear_term_square_approximation hb0 hx (by rw [hb]; omega) (Or.inl rfl) h)
        rw [padicValRat.mul hb0 hx, hb] at hk
        exact ⟨k - 1, by omega⟩

end CongruentNumberCurves.RankV2
