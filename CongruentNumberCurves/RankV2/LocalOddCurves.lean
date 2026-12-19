/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.LocalOdd

/-!
# Odd-prime rows for `E_n : y² = x³ - n² x` and `E'_n : y² = x³ + 4 n² x`

Let `p` be an odd prime with `v_p(n) = 1`, and write `χ_p` for the quadratic character of
the normalized unit residue.

* On `E_n` (`b = -n²`), when `p ≡ 1 (mod 4)`, the functional `χ_p + [χ_p(n) = -1] · v_p`
  vanishes on the descent image. When `p ≡ 3 (mod 4)` there is no condition.
* On `E'_n` (`b = 4 n²`), when `p ≡ 3 (mod 4)`, both `v_p` and `χ_p` vanish on the image;
  when `p ≡ 1 (mod 4)`, the functional `χ_p + [c = -1] · v_p` does, with
  `c = χ_p(2n) · (-1)^⌊p/4⌋`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2

open RankCertificates RankCertificates.LocalDescent RankCertificates.LocalValuations

variable {p : ℕ} [Fact p.Prime]

theorem unitResidue_neg_one : unitResidue p (-1) = -1 := by
  simp [unitResidue, normalizedUnit, rationalResidue, padicValRat.neg]

theorem ringChar_ne_two (hp : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp

theorem quadraticChar_neg_one_of_mod_four (hp4 : p % 4 = 1) :
    quadraticChar (ZMod p) (-1) = 1 := by
  have hp : p ≠ 2 := by
    rintro rfl
    norm_num at hp4
  rw [quadraticChar_neg_one (ringChar_ne_two hp), ZMod.card]
  exact ZMod.χ₄_nat_one_mod_four hp4

theorem unitCharacter_neg_one_of_mod_four (hp4 : p % 4 = 1) : unitCharacter p (-1) = 1 := by
  rw [unitCharacter, unitResidue_neg_one]
  exact quadraticChar_neg_one_of_mod_four hp4

theorem padicValRat_neg_sq {n : ℚ} (hn : padicValRat p n = 1) : padicValRat p (-n ^ 2) = 2 := by
  rw [padicValRat.neg, padicValRat.pow n, hn]
  norm_num

theorem ne_zero_of_valuation_one {n : ℚ} (hn : padicValRat p n = 1) : n ≠ 0 := by
  rintro rfl
  simp at hn

/-- The row of `E_n` at an odd prime `p ≡ 1 (mod 4)` with `v_p(n) = 1`. -/
theorem curveE_odd_row {n : ℚ} (hn : padicValRat p n = 1) (hp4 : p % 4 = 1)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (-n ^ 2)) :
    characterValuationLinear p (quadraticCharacterBit (unitCharacter p n)) (Additive.ofMul q) = 0 := by
  have hn0 := ne_zero_of_valuation_one hn
  apply characterValuation_image (unitCharacter p n) (padicValRat_neg_sq hn) _ _ hq
  · rw [show -n ^ 2 = -1 * n ^ 2 by ring, unitCharacter_mul p (by norm_num) (pow_ne_zero 2 hn0),
      unitCharacter_neg_one_of_mod_four hp4, unitCharacter_square p hn0, one_mul]
  · intro x hx _ hres
    rw [neg_neg, show n ^ 2 = n * n from pow_two n, unitResidue_mul p hn0 hn0, ← pow_two] at hres
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hres with h1 | h1
    · rw [unitCharacter, h1, ← unitCharacter]
    · rw [unitCharacter, h1, neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_mod_four hp4,
        one_mul, ← unitCharacter]

theorem padicValRat_four_sq (hp : p ≠ 2) {n : ℚ} (hn : padicValRat p n = 1) :
    padicValRat p (4 * n ^ 2) = 2 := by
  rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 (ne_zero_of_valuation_one hn)),
    valuation_four hp, padicValRat.pow n, hn]
  norm_num

theorem unitCharacter_four_sq {n : ℚ} (hn : n ≠ 0) : unitCharacter p (4 * n ^ 2) = 1 := by
  rw [show 4 * n ^ 2 = (2 * n) ^ 2 by ring]
  exact unitCharacter_square p (mul_ne_zero two_ne_zero hn)

/-- At a point with `v_p(x) = 1` on `E'_n`, the residue of `x` over that of `2n` squares to `-1`. -/
theorem curveEp_ratio_sq {n x : ℚ} (hn : n ≠ 0) (hx : x ≠ 0)
    (hres : unitResidue p x ^ 2 = unitResidue p (-(4 * n ^ 2))) :
    (unitResidue p x / unitResidue p (2 * n)) ^ 2 = -1 := by
  have h2n : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have hr : unitResidue p (2 * n) ≠ 0 := unitResidue_ne_zero p h2n
  rw [show -(4 * n ^ 2) = -1 * ((2 * n) * (2 * n)) by ring,
    unitResidue_mul p (by norm_num) (mul_ne_zero h2n h2n), unitResidue_mul p h2n h2n,
    unitResidue_neg_one] at hres
  rw [div_pow, hres]
  field_simp

/-- The valuation row of `E'_n` at an odd prime `p ≡ 3 (mod 4)` with `v_p(n) = 1`. -/
theorem curveEp_odd_valuation_row {n : ℚ} (hn : padicValRat p n = 1) (hp4 : p % 4 = 3)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (4 * n ^ 2)) :
    valuationParityLinear p (Additive.ofMul q) = 0 := by
  have hp : p ≠ 2 := by
    rintro rfl
    norm_num at hp4
  have hn0 := ne_zero_of_valuation_one hn
  apply valuationParity_image (padicValRat_four_sq hp hn) _ hq
  intro x hx _ hres
  have hsq : IsSquare (-1 : ZMod p) :=
    ⟨unitResidue p x / unitResidue p (2 * n), by rw [← pow_two, curveEp_ratio_sq hn0 hx hres]⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4

/-- The character row of `E'_n` at an odd prime `p ≡ 3 (mod 4)` with `v_p(n) = 1`. -/
theorem curveEp_odd_character_row {n : ℚ} (hn : padicValRat p n = 1) (hp4 : p % 4 = 3)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (4 * n ^ 2)) :
    characterValuationLinear p (quadraticCharacterBit 1) (Additive.ofMul q) = 0 := by
  have hp : p ≠ 2 := by
    rintro rfl
    norm_num at hp4
  have hn0 := ne_zero_of_valuation_one hn
  apply characterValuation_image 1 (padicValRat_four_sq hp hn) (unitCharacter_four_sq hn0) _ hq
  intro x hx _ hres
  have hsq : IsSquare (-1 : ZMod p) :=
    ⟨unitResidue p x / unitResidue p (2 * n), by rw [← pow_two, curveEp_ratio_sq hn0 hx hres]⟩
  exact ((ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4).elim

/-- The sign `(-1)^⌊p/4⌋`, the quadratic character of a square root of `-1` modulo `p`. -/
def quarterSign (p : ℕ) : ℤ := if Even (p / 4) then 1 else -1

theorem quadraticChar_sqrt_neg_one (hp4 : p % 4 = 1) {i : ZMod p} (hi : i ^ 2 = -1) :
    quadraticChar (ZMod p) i = quarterSign p := by
  have hp : p ≠ 2 := by
    rintro rfl
    norm_num at hp4
  have hi0 : i ≠ 0 := by
    rintro rfl
    have h1 : (1 : ZMod p) = 0 := by
      rw [← neg_eq_zero, ← hi]
      ring
    exact one_ne_zero h1
  have hpow : i ^ (p / 2) = (-1) ^ (p / 4) := by
    rw [show p / 2 = 2 * (p / 4) by omega, pow_mul, hi]
  rw [quadraticChar_eq_pow_of_char_ne_two (ringChar_ne_two hp) hi0, ZMod.card, hpow, quarterSign]
  have hne : (-1 : ZMod p) ≠ 1 := by
    have := Ring.neg_one_ne_one_of_char_ne_two (ringChar_ne_two hp)
    exact this
  rcases Nat.even_or_odd (p / 4) with he | ho
  · rw [he.neg_one_pow, if_pos rfl, if_pos he]
  · rw [ho.neg_one_pow, if_neg hne, if_neg (Nat.not_even_iff_odd.mpr ho)]

/-- The row of `E'_n` at an odd prime `p ≡ 1 (mod 4)` with `v_p(n) = 1`. -/
theorem curveEp_odd_row {n : ℚ} (hn : padicValRat p n = 1) (hp4 : p % 4 = 1)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (4 * n ^ 2)) :
    characterValuationLinear p
      (quadraticCharacterBit (unitCharacter p (2 * n) * quarterSign p)) (Additive.ofMul q) = 0 := by
  have hp : p ≠ 2 := by
    rintro rfl
    norm_num at hp4
  have hn0 := ne_zero_of_valuation_one hn
  apply characterValuation_image _ (padicValRat_four_sq hp hn) (unitCharacter_four_sq hn0) _ hq
  intro x hx _ hres
  have hi := curveEp_ratio_sq hn0 hx hres
  have hr : unitResidue p (2 * n) ≠ 0 := unitResidue_ne_zero p (mul_ne_zero two_ne_zero hn0)
  have hxr : unitResidue p x = unitResidue p (2 * n) * (unitResidue p x / unitResidue p (2 * n)) := by
    field_simp
  rw [unitCharacter, hxr, map_mul, quadraticChar_sqrt_neg_one hp4 hi, ← unitCharacter]

end CongruentNumberCurves.RankV2
