/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.Res2

/-!
# Local conditions at `2` for `E_n` and its two-isogenous partner

Write a nonzero rational `x` as `2^e u` with `u` of `2`-adic valuation zero. For a point
`(x, y)` on `y² = x³ + b x` we split on `e`, rescale `y` so that the equation lives among
rationals with odd denominator, reduce it modulo `16`, and finish with a finite check.

* `E_n`, `n` odd and `n ≡ ±1 (mod 8)`: the odd part of `x` is `±1 (mod 8)`.
* `E'_n` (`b = 4 n²`), `n` odd: the odd part of `x` is `1 (mod 4)`; if moreover
  `n ≡ ±3 (mod 8)`, then `v_2(x)` is even.
* `E'_n` with `n = 2 m`, `m` odd (`b = 16 m²`): `v_2(x)` is even and the odd part of `x`
  is `1 (mod 8)`.

These give the rows at `2` of the rank certificates.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2

open RankCertificates RankCertificates.LocalDescent RankCertificates.LocalValuations

/-! ## Finite checks modulo `16` -/

theorem mod16_cubic : ∀ U Y : ZMod (2 ^ 4), Odd16 U → Y ^ 2 = U ^ 3 → U.val % 8 = 1 := by
  decide

theorem mod16_E_unit : ∀ U N Y : ZMod (2 ^ 4), Odd16 U → (N.val % 8 = 1 ∨ N.val % 8 = 7) →
    Y ^ 2 = U ^ 3 - N ^ 2 * U → twoBit U = 0 := by
  decide

theorem mod16_E_linear : ∀ U N Y : ZMod (2 ^ 4), Odd16 U → Odd16 N →
    Y ^ 2 = -(N ^ 2 * U) → twoBit U = 0 := by
  decide

theorem mod16_Ep_unit : ∀ U N Y : ZMod (2 ^ 4), Odd16 U → Odd16 N →
    Y ^ 2 = U ^ 3 + 4 * N ^ 2 * U → minusOneBit U = 0 := by
  decide

theorem mod16_Ep_one : ∀ U N Y : ZMod (2 ^ 4), Odd16 U → (N.val % 8 = 1 ∨ N.val % 8 = 7) →
    2 * Y ^ 2 = U * (U ^ 2 + N ^ 2) → minusOneBit U = 0 := by
  decide

theorem mod16_Ep_one_false : ∀ U N Y : ZMod (2 ^ 4), Odd16 U → (N.val % 8 = 3 ∨ N.val % 8 = 5) →
    2 * Y ^ 2 = U * (U ^ 2 + N ^ 2) → False := by
  decide

theorem mod16_Ep_two : ∀ U N Y : ZMod (2 ^ 4), Odd16 U → Odd16 N →
    Y ^ 2 = 4 * U ^ 3 + N ^ 2 * U → minusOneBit U = 0 := by
  decide

theorem mod16_square_mul : ∀ U N Y : ZMod (2 ^ 4), Odd16 U → Odd16 N →
    Y ^ 2 = N ^ 2 * U → U.val % 8 = 1 := by
  decide

theorem mod16_Epe_one : ∀ U M Y : ZMod (2 ^ 4), Odd16 U →
    2 * Y ^ 2 = U * (U ^ 2 + 4 * M ^ 2) → False := by
  decide

theorem mod16_Epe_two : ∀ U M Y : ZMod (2 ^ 4), Odd16 U → Odd16 M →
    Y ^ 2 = U * (U ^ 2 + M ^ 2) → False := by
  decide

theorem mod16_bits_of_one : ∀ U : ZMod (2 ^ 4), U.val % 8 = 1 →
    minusOneBit U = 0 ∧ twoBit U = 0 := by
  decide

theorem mod16_neg_sq : ∀ N : ZMod (2 ^ 4), Odd16 N → twoBit (-(N ^ 2)) = 0 := by
  decide

theorem mod16_sq : ∀ N : ZMod (2 ^ 4), Odd16 N → (N ^ 2).val % 8 = 1 := by
  decide

theorem mod16_two_pow_four (J : ℕ) :
    ((2 : ZMod (2 ^ 4)) ^ J) ^ 4 = 0 ∨ ((2 : ZMod (2 ^ 4)) ^ J) ^ 4 = 1 := by
  cases J with
  | zero => right; simp
  | succ J =>
    left
    rw [← pow_mul, show (J + 1) * 4 = 4 + J * 4 by ring, pow_add]
    have h : (2 : ZMod (2 ^ 4)) ^ 4 = 0 := by decide
    rw [h, zero_mul]

theorem mod16_sixteen : (16 : ZMod (2 ^ 4)) = 0 := by decide

/-! ## Integrality and valuations -/

theorem int2_ofNat (k : ℕ) [k.AtLeastTwo] : Int2 (OfNat.ofNat k : ℚ) := by
  simp [Int2]

theorem int2_one : Int2 (1 : ℚ) := by simp [Int2]

theorem res16_ofNat (k : ℕ) [k.AtLeastTwo] :
    res16 (OfNat.ofNat k : ℚ) = (OfNat.ofNat k : ZMod (2 ^ 4)) := by
  have h := res16_intCast (k : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at h
  exact h

theorem res16_one : res16 (1 : ℚ) = 1 := by
  simpa using res16_intCast 1

/-- Integrality of a polynomial expression in rationals with odd denominator. -/
macro "int2" : tactic => `(tactic| repeat' first | assumption | exact int2_one | exact int2_ofNat _ | apply Int2.mul | apply Int2.add | apply Int2.sub | apply Int2.neg | apply Int2.pow)

theorem valuation_nonneg_of_int2 {q : ℚ} (hq : Int2 q) : 0 ≤ padicValRat 2 q := by
  unfold padicValRat
  rw [padicValNat.eq_zero_of_not_dvd hq]
  simp

theorem Int2.of_sq {Y : ℚ} (h : Int2 (Y ^ 2)) : Int2 Y := by
  intro hd
  apply h
  rw [Rat.den_pow]
  exact dvd_pow hd two_ne_zero

theorem padicValRat_two_pow (k : ℕ) : padicValRat 2 ((2 : ℚ) ^ k) = k := by
  rw [padicValRat.pow, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self one_lt_two,
    mul_one]

/-- If `y² = 8 s` with `s` integral at `2`, then `y / 4` is integral at `2`. -/
theorem int2_div_four {y s : ℚ} (hs : Int2 s) (h : y ^ 2 = 8 * s) : Int2 (y / 4) := by
  by_cases hy : y = 0
  · rw [hy, zero_div]
    simpa using int2_intCast 0
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp h)
  apply int2_of_valuation_nonneg
  have h8 : padicValRat 2 (8 : ℚ) = 3 := by
    rw [show (8 : ℚ) = 2 ^ 3 by norm_num, padicValRat_two_pow]
    norm_num
  have h4 : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat_two_pow]
    norm_num
  have hv := congrArg (padicValRat 2) h
  rw [padicValRat.pow, padicValRat.mul (by norm_num) hs0, h8] at hv
  have hsv := valuation_nonneg_of_int2 hs
  rw [padicValRat.div hy (by norm_num), h4]
  push_cast at hv
  omega

/-- The decomposition `x = u · 2^e`. -/
theorem eq_unit_mul_zpow {x : ℚ} (_hx : x ≠ 0) :
    x = normalizedUnit 2 x * (2 : ℚ) ^ padicValRat 2 x := by
  simp only [normalizedUnit, Nat.cast_ofNat]
  rw [div_mul_cancel₀ _ (zpow_ne_zero _ two_ne_zero)]

theorem two_zpow_even_pos {e : ℤ} (he : Even e) (hpos : 0 < e) :
    ∃ J : ℕ, (2 : ℚ) ^ e = 4 * ((2 : ℚ) ^ J) ^ 2 := by
  obtain ⟨k, rfl⟩ := he
  refine ⟨k.toNat - 1, ?_⟩
  rw [show k + k = (((k.toNat - 1) * 2 + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_add, pow_mul]
  ring

theorem two_zpow_even_pos_two {e : ℤ} (he : Even e) (hpos : 2 < e) :
    ∃ J : ℕ, (2 : ℚ) ^ e = 16 * ((2 : ℚ) ^ J) ^ 2 := by
  obtain ⟨k, rfl⟩ := he
  refine ⟨k.toNat - 2, ?_⟩
  rw [show k + k = (((k.toNat - 2) * 2 + 4 : ℕ) : ℤ) by omega, zpow_natCast, pow_add, pow_mul]
  ring

theorem two_zpow_even_neg {e : ℤ} (he : Even e) (hneg : e < 0) :
    ∃ J : ℕ, (2 : ℚ) ^ e = (4 * ((2 : ℚ) ^ J) ^ 2)⁻¹ := by
  obtain ⟨k, rfl⟩ := he
  refine ⟨(-k).toNat - 1, ?_⟩
  rw [show k + k = -((((-k).toNat - 1) * 2 + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
    pow_add, pow_mul]
  ring

/-- Common data of a point: the unit part `u` of `x`, integral with odd residue. -/
theorem unit_part {x : ℚ} (hx : x ≠ 0) :
    Int2 (normalizedUnit 2 x) ∧ Odd16 (res16 (normalizedUnit 2 x)) :=
  ⟨int2_of_valuation_nonneg (normalizedUnit_valuation_zero 2 hx).ge, oddResidue_odd hx⟩

theorem normalizedUnit_of_valuation_zero {q : ℚ} (hq : padicValRat 2 q = 0) :
    normalizedUnit 2 q = q := by
  simp [normalizedUnit, hq]

/-! ## Points of `E_n`, `n` odd -/

theorem curveE_two_point {n x y : ℚ} (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0)
    (hn8 : (res16 n).val % 8 = 1 ∨ (res16 n).val % 8 = 7)
    (hx : x ≠ 0) (h : OnCurve 0 (-n ^ 2) x y) : twoBit (oddResidue x) = 0 := by
  have hnI : Int2 n := int2_of_valuation_nonneg hn.ge
  have hnO : Odd16 (res16 n) := res16_odd_of_valuation_zero hn0 hn
  obtain ⟨huI, huO⟩ := unit_part hx
  have hxu := eq_unit_mul_zpow hx
  set u := normalizedUnit 2 x with hu
  have hy : y ^ 2 = x ^ 3 - n ^ 2 * x := by
    unfold OnCurve at h
    rw [h]
    ring
  change twoBit (res16 u) = 0
  have hbv : 0 ≤ padicValRat 2 (-n ^ 2) := by
    rw [padicValRat.neg, padicValRat.pow, hn]
    simp
  rcases lt_trichotomy (padicValRat 2 x) 0 with hneg | hzero | hpos
  · obtain ⟨J, hJ⟩ := two_zpow_even_neg
      (x_valuation_even_of_negative (p := 2) (by simp) hbv hx hneg h) hneg
    set s := (2 : ℚ) ^ J
    have hsr : res16 s = (2 : ZMod (2 ^ 4)) ^ J := by
      show res16 ((2 : ℚ) ^ J) = _
      rw [res16_pow (int2_ofNat 2) J, res16_ofNat 2]
    have hs0 : s ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsI : Int2 s := by int2
    rw [hJ] at hxu
    have hY : (8 * s ^ 3 * y) ^ 2 = u ^ 3 - 16 * s ^ 4 * n ^ 2 * u := by
      rw [mul_pow, hy, hxu]
      field_simp
      ring
    have hYI : Int2 (8 * s ^ 3 * y) := Int2.of_sq (by rw [hY]; int2)
    have hres := congrArg res16 hY
    simp (disch := int2) only [res16_mul, res16_sub, res16_pow, res16_ofNat 16, hsr] at hres
    rw [mod16_sixteen] at hres
    exact (mod16_bits_of_one _ (mod16_cubic _ (res16 (8 * s ^ 3 * y)) huO (by linear_combination hres))).2
  · rw [hzero, zpow_zero, mul_one] at hxu
    rw [hxu] at hy
    have hYI : Int2 y := Int2.of_sq (by rw [hy]; int2)
    have hres := congrArg res16 hy
    simp (disch := int2) only [res16_mul, res16_sub, res16_pow] at hres
    exact mod16_E_unit _ _ _ huO hn8 hres
  · have hbz : padicValRat 2 (-n ^ 2) = 0 := by
      rw [padicValRat.neg, padicValRat.pow, hn]
      simp
    obtain ⟨J, hJ⟩ := two_zpow_even_pos
      (x_valuation_even_of_positive (p := 2) (by simp) hbz (neg_ne_zero.mpr (pow_ne_zero 2 hn0))
        hx hpos h) hpos
    set s := (2 : ℚ) ^ J
    have hsr : res16 s = (2 : ZMod (2 ^ 4)) ^ J := by
      show res16 ((2 : ℚ) ^ J) = _
      rw [res16_pow (int2_ofNat 2) J, res16_ofNat 2]
    have hs0 : s ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsI : Int2 s := by int2
    rw [hJ] at hxu
    have hY : (y / (2 * s)) ^ 2 = 16 * s ^ 4 * u ^ 3 - n ^ 2 * u := by
      rw [div_pow, hy, hxu]
      field_simp
      ring
    have hYI : Int2 (y / (2 * s)) := Int2.of_sq (by rw [hY]; int2)
    have hres := congrArg res16 hY
    simp (disch := int2) only [res16_mul, res16_sub, res16_pow, res16_ofNat 16, hsr] at hres
    rw [mod16_sixteen] at hres
    exact mod16_E_linear _ _ (res16 (y / (2 * s))) huO hnO (by linear_combination hres)

/-! ## Points of `E'_n`, `n` odd -/

theorem curveEp_odd_two_point {n x y : ℚ} (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0)
    (hx : x ≠ 0) (h : OnCurve 0 (4 * n ^ 2) x y) :
    minusOneBit (oddResidue x) = 0 ∧
      ((res16 n).val % 8 = 3 ∨ (res16 n).val % 8 = 5 → Even (padicValRat 2 x)) := by
  have hnI : Int2 n := int2_of_valuation_nonneg hn.ge
  have hnO : Odd16 (res16 n) := res16_odd_of_valuation_zero hn0 hn
  obtain ⟨huI, huO⟩ := unit_part hx
  have hxu := eq_unit_mul_zpow hx
  set u := normalizedUnit 2 x with hu
  have hy : y ^ 2 = x ^ 3 + 4 * n ^ 2 * x := by
    unfold OnCurve at h
    rw [h]
    ring
  change minusOneBit (res16 u) = 0 ∧ _
  have hb0 : (4 * n ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hn0)
  have hbv : padicValRat 2 (4 * n ^ 2) = 2 := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hn0), padicValRat.pow, hn,
      show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat_two_pow]
    norm_num
  rcases lt_trichotomy (padicValRat 2 x) 0 with hneg | hzero | hpos
  · have he := x_valuation_even_of_negative (p := 2) (by simp) (by rw [hbv]; norm_num) hx hneg h
    obtain ⟨J, hJ⟩ := two_zpow_even_neg he hneg
    set s := (2 : ℚ) ^ J
    have hsr : res16 s = (2 : ZMod (2 ^ 4)) ^ J := by
      show res16 ((2 : ℚ) ^ J) = _
      rw [res16_pow (int2_ofNat 2) J, res16_ofNat 2]
    have hs0 : s ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsI : Int2 s := by int2
    rw [hJ] at hxu
    have hY : (8 * s ^ 3 * y) ^ 2 = u ^ 3 + 16 * (4 * s ^ 4 * n ^ 2 * u) := by
      rw [mul_pow, hy, hxu]
      field_simp
      ring
    have hYI : Int2 (8 * s ^ 3 * y) := Int2.of_sq (by rw [hY]; int2)
    have hres := congrArg res16 hY
    simp (disch := int2) only [res16_mul, res16_add, res16_pow, res16_ofNat 4, res16_ofNat 16, hsr] at hres
    rw [mod16_sixteen] at hres
    exact ⟨(mod16_bits_of_one _ (mod16_cubic _ (res16 (8 * s ^ 3 * y)) huO (by linear_combination hres))).1,
      fun _ => he⟩
  · rw [hzero, zpow_zero, mul_one] at hxu
    rw [hxu] at hy
    have hYI : Int2 y := Int2.of_sq (by rw [hy]; int2)
    have hres := congrArg res16 hy
    simp (disch := int2) only [res16_mul, res16_add, res16_pow, res16_ofNat 4] at hres
    exact ⟨mod16_Ep_unit _ _ _ huO hnO hres, fun _ => by rw [hzero]; exact even_iff_two_dvd.mpr (dvd_zero 2)⟩
  · by_cases h1 : padicValRat 2 x = 1
    · rw [h1, zpow_one] at hxu
      have hs : y ^ 2 = 8 * (u * (u ^ 2 + n ^ 2)) := by
        rw [hxu] at hy
        linear_combination hy
      have hYI : Int2 (y / 4) := int2_div_four (by int2) hs
      have hY : 2 * (y / 4) ^ 2 = u * (u ^ 2 + n ^ 2) := by
        rw [div_pow, hs]
        ring
      have hres := congrArg res16 hY
      simp (disch := int2) only [res16_mul, res16_add, res16_pow, res16_ofNat 2] at hres
      refine ⟨?_, fun h35 => (mod16_Ep_one_false _ _ _ huO h35 hres).elim⟩
      have hodd : (res16 n).val % 2 = 1 := hnO
      have hcases : (res16 n).val % 8 = 1 ∨ (res16 n).val % 8 = 7 ∨
          (res16 n).val % 8 = 3 ∨ (res16 n).val % 8 = 5 := by omega
      rcases hcases with h17 | h17 | h35 | h35
      · exact mod16_Ep_one _ _ _ huO (Or.inl h17) hres
      · exact mod16_Ep_one _ _ _ huO (Or.inr h17) hres
      · exact (mod16_Ep_one_false _ _ _ huO (Or.inl h35) hres).elim
      · exact (mod16_Ep_one_false _ _ _ huO (Or.inr h35) hres).elim
    · have hpos2 : 1 < padicValRat 2 x := by omega
      have hev := linear_term_valuation_even (p := 2) hb0 hx (by rw [hbv]; omega) (Or.inl rfl) h
      rw [hbv] at hev
      have he : Even (padicValRat 2 x) := by
        obtain ⟨k, hk⟩ := hev
        exact ⟨k - 1, by omega⟩
      obtain ⟨J, hJ⟩ := two_zpow_even_pos he hpos
      set s := (2 : ℚ) ^ J
      have hsr : res16 s = (2 : ZMod (2 ^ 4)) ^ J := by
        show res16 ((2 : ℚ) ^ J) = _
        rw [res16_pow (int2_ofNat 2) J, res16_ofNat 2]
      have hs0 : s ≠ 0 := pow_ne_zero _ two_ne_zero
      have hsI : Int2 s := by int2
      rw [hJ] at hxu
      have hY : (y / (4 * s)) ^ 2 = 4 * s ^ 4 * u ^ 3 + n ^ 2 * u := by
        rw [div_pow, hy, hxu]
        field_simp
      have hYI : Int2 (y / (4 * s)) := Int2.of_sq (by rw [hY]; int2)
      have hres := congrArg res16 hY
      simp (disch := int2) only [res16_mul, res16_add, res16_pow, res16_ofNat 4, hsr] at hres
      refine ⟨?_, fun _ => he⟩
      rcases mod16_two_pow_four J with hz | hz
      · rw [hz] at hres
        exact (mod16_bits_of_one _ (mod16_square_mul _ _ (res16 (y / (4 * s))) huO hnO
          (by linear_combination hres))).1
      · rw [hz] at hres
        exact mod16_Ep_two _ _ (res16 (y / (4 * s))) huO hnO (by linear_combination hres)

/-! ## Points of `E'_n`, `n = 2 m` with `m` odd -/

theorem curveEp_even_two_point {m x y : ℚ} (hm0 : m ≠ 0) (hm : padicValRat 2 m = 0)
    (hx : x ≠ 0) (h : OnCurve 0 (16 * m ^ 2) x y) :
    Even (padicValRat 2 x) ∧ (oddResidue x).val % 8 = 1 := by
  have hmI : Int2 m := int2_of_valuation_nonneg hm.ge
  have hmO : Odd16 (res16 m) := res16_odd_of_valuation_zero hm0 hm
  obtain ⟨huI, huO⟩ := unit_part hx
  have hxu := eq_unit_mul_zpow hx
  set u := normalizedUnit 2 x with hu
  have hy : y ^ 2 = x ^ 3 + 16 * m ^ 2 * x := by
    unfold OnCurve at h
    rw [h]
    ring
  change _ ∧ (res16 u).val % 8 = 1
  have hb0 : (16 * m ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0)
  have hbv : padicValRat 2 (16 * m ^ 2) = 4 := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hm0), padicValRat.pow, hm,
      show (16 : ℚ) = 2 ^ 4 by norm_num, padicValRat_two_pow]
    norm_num
  rcases lt_trichotomy (padicValRat 2 x) 0 with hneg | hzero | hpos
  · have he := x_valuation_even_of_negative (p := 2) (by simp) (by rw [hbv]; norm_num) hx hneg h
    obtain ⟨J, hJ⟩ := two_zpow_even_neg he hneg
    set s := (2 : ℚ) ^ J
    have hsr : res16 s = (2 : ZMod (2 ^ 4)) ^ J := by
      show res16 ((2 : ℚ) ^ J) = _
      rw [res16_pow (int2_ofNat 2) J, res16_ofNat 2]
    have hs0 : s ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsI : Int2 s := by int2
    rw [hJ] at hxu
    have hY : (8 * s ^ 3 * y) ^ 2 = u ^ 3 + 16 * (16 * s ^ 4 * m ^ 2 * u) := by
      rw [mul_pow, hy, hxu]
      field_simp
      ring
    have hYI : Int2 (8 * s ^ 3 * y) := Int2.of_sq (by rw [hY]; int2)
    have hres := congrArg res16 hY
    simp (disch := int2) only [res16_mul, res16_add, res16_pow, res16_ofNat 16, hsr] at hres
    rw [mod16_sixteen] at hres
    exact ⟨he, mod16_cubic _ (res16 (8 * s ^ 3 * y)) huO (by linear_combination hres)⟩
  · rw [hzero, zpow_zero, mul_one] at hxu
    rw [hxu] at hy
    have hYI : Int2 y := Int2.of_sq (by rw [hy]; int2)
    have hres := congrArg res16 hy
    simp (disch := int2) only [res16_mul, res16_add, res16_pow, res16_ofNat 16] at hres
    rw [mod16_sixteen] at hres
    exact ⟨by rw [hzero]; exact even_iff_two_dvd.mpr (dvd_zero 2),
      mod16_cubic _ (res16 y) huO (by linear_combination hres)⟩
  · by_cases h1 : padicValRat 2 x = 1
    · exfalso
      rw [h1, zpow_one] at hxu
      have hs : y ^ 2 = 8 * (u * (u ^ 2 + 4 * m ^ 2)) := by
        rw [hxu] at hy
        linear_combination hy
      have hYI : Int2 (y / 4) := int2_div_four (by int2) hs
      have hY : 2 * (y / 4) ^ 2 = u * (u ^ 2 + 4 * m ^ 2) := by
        rw [div_pow, hs]
        ring
      have hres := congrArg res16 hY
      simp (disch := int2) only [res16_mul, res16_add, res16_pow, res16_ofNat 2, res16_ofNat 4] at hres
      exact mod16_Epe_one _ _ _ huO hres
    by_cases h2 : padicValRat 2 x = 2
    · exfalso
      rw [h2, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast] at hxu
      have hY : (y / 8) ^ 2 = u * (u ^ 2 + m ^ 2) := by
        rw [hxu] at hy
        rw [div_pow, hy]
        ring
      have hYI : Int2 (y / 8) := Int2.of_sq (by rw [hY]; int2)
      have hres := congrArg res16 hY
      simp (disch := int2) only [res16_mul, res16_add, res16_pow] at hres
      exact mod16_Epe_two _ _ _ huO hmO hres
    have hpos3 : 2 < padicValRat 2 x := by omega
    have hev := linear_term_valuation_even (p := 2) hb0 hx (by rw [hbv]; omega) (Or.inl rfl) h
    rw [hbv] at hev
    have he : Even (padicValRat 2 x) := by
      obtain ⟨k, hk⟩ := hev
      exact ⟨k - 2, by omega⟩
    obtain ⟨J, hJ⟩ := two_zpow_even_pos_two he hpos3
    set s := (2 : ℚ) ^ J
    have hsr : res16 s = (2 : ZMod (2 ^ 4)) ^ J := by
      show res16 ((2 : ℚ) ^ J) = _
      rw [res16_pow (int2_ofNat 2) J, res16_ofNat 2]
    have hs0 : s ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsI : Int2 s := by int2
    rw [hJ] at hxu
    have hY : (y / (16 * s)) ^ 2 = 16 * (s ^ 4 * u ^ 3) + m ^ 2 * u := by
      rw [div_pow, hy, hxu]
      field_simp
    have hYI : Int2 (y / (16 * s)) := Int2.of_sq (by rw [hY]; int2)
    have hres := congrArg res16 hY
    simp (disch := int2) only [res16_mul, res16_add, res16_pow, res16_ofNat 16, hsr] at hres
    rw [mod16_sixteen] at hres
    exact ⟨he, mod16_square_mul _ _ (res16 (y / (16 * s))) huO hmO (by linear_combination hres)⟩


/-! ## The rows at `2` vanish on the image -/

theorem residueBit_one {β : ZMod (2 ^ 4) → ZMod 2} (hβ : ResidueBit β) :
    β (oddResidue 1) = 0 := by
  have h := hβ.map_sq (oddResidue 1) (oddResidue_odd one_ne_zero)
  rwa [← oddResidue_mul one_ne_zero one_ne_zero, one_mul] at h

theorem residueBit_square {β : ZMod (2 ^ 4) → ZMod 2} (hβ : ResidueBit β) {z : ℚ}
    (hz : z ≠ 0) : β (oddResidue (z * z)) = 0 := by
  rw [oddResidue_mul hz hz]
  exact hβ.map_sq _ (oddResidue_odd hz)

/-- A residue bit vanishes on the image as soon as it vanishes on `b` and on the
`x`-coordinates of affine points. -/
theorem residueBit_image {β : ZMod (2 ^ 4) → ZMod 2} (hβ : ResidueBit β) {b : ℚ}
    (hb0 : b ≠ 0) (hbβ : β (oddResidue b) = 0)
    (hpt : ∀ x y : ℚ, x ≠ 0 → OnCurve 0 b x y → β (oddResidue x) = 0)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 b) :
    residueBitLinear hβ (Additive.ofMul q) = 0 := by
  obtain ⟨P, rfl⟩ := hq
  cases P with
  | zero =>
    change residueBitLinear hβ (Additive.ofMul 1) = 0
    rw [← rationalSquareClass_one, residueBitLinear_apply hβ one_ne_zero]
    exact residueBit_one hβ
  | some x y hP =>
    by_cases hx : x = 0
    · simp only [twoIsogenyClass, hx, ite_true]
      rw [residueBitLinear_apply hβ hb0]
      exact hbβ
    · simp only [twoIsogenyClass, hx, ite_false]
      rw [residueBitLinear_apply hβ hx]
      exact hpt x y hx ((onCurve_iff_equation _ _ _ _).mpr hP.1)

/-- The parity of `v_2` vanishes on the image when it is even on `b` and on the
`x`-coordinates of affine points. -/
theorem valuationParityTwo_image {b : ℚ} (hb0 : b ≠ 0) (hbv : Even (padicValRat 2 b))
    (hpt : ∀ x y : ℚ, x ≠ 0 → OnCurve 0 b x y → Even (padicValRat 2 x))
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 b) :
    valuationParityLinear 2 (Additive.ofMul q) = 0 := by
  apply primeParity_zero_of_evenValuationClass Nat.prime_two q
  obtain ⟨P, rfl⟩ := hq
  cases P with
  | zero =>
    change EvenValuationClass 2 1
    rw [← rationalSquareClass_one]
    exact evenValuationClass_of_representative one_ne_zero
      (by rw [padicValRat.one]; exact ⟨0, rfl⟩)
  | some x y hP =>
    by_cases hx : x = 0
    · simp only [twoIsogenyClass, hx, ite_true]
      exact evenValuationClass_of_representative hb0 hbv
    · simp only [twoIsogenyClass, hx, ite_false]
      exact evenValuationClass_of_representative hx
        (hpt x y hx ((onCurve_iff_equation _ _ _ _).mpr hP.1))

/-! ## The rows for the two curves -/

theorem oddResidue_of_valuation_zero {q : ℚ} (hq : padicValRat 2 q = 0) :
    oddResidue q = res16 q := by
  rw [oddResidue, normalizedUnit_of_valuation_zero hq]

/-- `E_n`, `n` odd and `n ≡ ±1 (mod 8)`: the odd part is `±1 (mod 8)` on the image. -/
theorem curveE_two_row {n : ℚ} (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0)
    (hn8 : (res16 n).val % 8 = 1 ∨ (res16 n).val % 8 = 7)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (-n ^ 2)) :
    twoLinear (Additive.ofMul q) = 0 := by
  have hnI : Int2 n := int2_of_valuation_nonneg hn.ge
  have hv : padicValRat 2 (-n ^ 2) = 0 := by
    rw [padicValRat.neg, padicValRat.pow, hn]
    simp
  refine residueBit_image twoBit_residueBit (neg_ne_zero.mpr (pow_ne_zero 2 hn0)) ?_
    (fun x y hx h => curveE_two_point hn0 hn hn8 hx h) hq
  rw [oddResidue_of_valuation_zero hv, res16_neg (hnI.pow 2), res16_pow hnI]
  exact mod16_neg_sq _ (res16_odd_of_valuation_zero hn0 hn)

/-- `E'_n`, `n` odd: the odd part is `1 (mod 4)` on the image. -/
theorem curveEp_odd_two_row {n : ℚ} (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (4 * n ^ 2)) :
    minusOneLinear (Additive.ofMul q) = 0 := by
  have h2n : (2 * n : ℚ) ≠ 0 := mul_ne_zero two_ne_zero hn0
  refine residueBit_image minusOneBit_residueBit
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn0)) ?_
    (fun x y hx h => (curveEp_odd_two_point hn0 hn hx h).1) hq
  rw [show (4 * n ^ 2 : ℚ) = (2 * n) * (2 * n) by ring]
  exact residueBit_square minusOneBit_residueBit h2n

/-- `E'_n`, `n ≡ ±3 (mod 8)`: `v_2` is even on the image. -/
theorem curveEp_odd_two_parity_row {n : ℚ} (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0)
    (hn8 : (res16 n).val % 8 = 3 ∨ (res16 n).val % 8 = 5)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (4 * n ^ 2)) :
    valuationParityLinear 2 (Additive.ofMul q) = 0 := by
  have hb0 : (4 * n ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hn0)
  refine valuationParityTwo_image hb0 ?_
    (fun x y hx h => (curveEp_odd_two_point hn0 hn hx h).2 hn8) hq
  rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hn0), padicValRat.pow, hn,
    show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat_two_pow]
  exact ⟨1, by norm_num⟩

/-- `E'_n`, `n = 2 m` with `m` odd: `v_2` is even on the image. -/
theorem curveEp_even_two_parity_row {m : ℚ} (hm0 : m ≠ 0) (hm : padicValRat 2 m = 0)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (16 * m ^ 2)) :
    valuationParityLinear 2 (Additive.ofMul q) = 0 := by
  have hb0 : (16 * m ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0)
  refine valuationParityTwo_image hb0 ?_
    (fun x y hx h => (curveEp_even_two_point hm0 hm hx h).1) hq
  rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hm0), padicValRat.pow, hm,
    show (16 : ℚ) = 2 ^ 4 by norm_num, padicValRat_two_pow]
  exact ⟨2, by norm_num⟩

/-- `E'_n`, `n = 2 m` with `m` odd: the odd part is `1 (mod 4)` on the image. -/
theorem curveEp_even_minusOne_row {m : ℚ} (hm0 : m ≠ 0) (hm : padicValRat 2 m = 0)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (16 * m ^ 2)) :
    minusOneLinear (Additive.ofMul q) = 0 := by
  have h4m : (4 * m : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hm0
  refine residueBit_image minusOneBit_residueBit
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0)) ?_
    (fun x y hx h => (mod16_bits_of_one _ (curveEp_even_two_point hm0 hm hx h).2).1) hq
  rw [show (16 * m ^ 2 : ℚ) = (4 * m) * (4 * m) by ring]
  exact residueBit_square minusOneBit_residueBit h4m

/-- `E'_n`, `n = 2 m` with `m` odd: the odd part is `±1 (mod 8)` on the image. -/
theorem curveEp_even_two_row {m : ℚ} (hm0 : m ≠ 0) (hm : padicValRat 2 m = 0)
    {q : RationalSquareClasses} (hq : q ∈ twoIsogenyImage 0 (16 * m ^ 2)) :
    twoLinear (Additive.ofMul q) = 0 := by
  have h4m : (4 * m : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hm0
  refine residueBit_image twoBit_residueBit
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0)) ?_
    (fun x y hx h => (mod16_bits_of_one _ (curveEp_even_two_point hm0 hm hx h).2).2) hq
  rw [show (16 * m ^ 2 : ℚ) = (4 * m) * (4 * m) by ring]
  exact residueBit_square twoBit_residueBit h4m

end CongruentNumberCurves.RankV2
