/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.Assemble
public import CongruentNumberCurves.RankV2.Scale
public import CongruentNumberCurves.RankV2.SecondDescent

/-! # The exact rank for `n = 1513` and `n = 2329`: a second descent

For these two curves the local conditions used in version 2 leave 8 classes on the side of
`E' : y² = x³ + 4n²x`, while the image there has only 2. A point of `E'` with `x = d s²`
gives a solution of the quartic `N² = d M⁴ + d m² e⁴` (`m = 2n/d`, `M`, `e` coprime), and for
`d = 2, 17, 34` the quartics have none (`SecondDescent.class_*`, a second descent). With the
image a group, this leaves exactly `{1, [2n]}`; with the image on `E`, checked as in version 2,
the rank is exactly 2.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.ExactRankSha

open RankCertificates CongruentNumberCurves.RankV2

/-! ## From a point to the quartic -/

/-- A rational number whose square is an integer is an integer. -/
theorem eq_num_of_sq_eq_int {q : ℚ} {k : ℤ} (h : q ^ 2 = k) : (q.num : ℚ) = q := by
  have h1 : q.den ^ 2 = 1 := by
    rw [← Rat.den_pow, h]
    simp
  have h2 : q.den = 1 := by
    have := q.den_pos
    nlinarith
  exact (Rat.den_eq_one_iff q).mp h2

/-- A point of `y² = x³ + 4n²x` with `x = d s²` gives a coprime solution of
`N² = d M⁴ + d m² e⁴` when `d m = 2 n`. -/
theorem quartic_of_point {n d m : ℤ} (hd : d ≠ 0) (hdm : d * m = 2 * n) {x y s : ℚ}
    (hs : s ≠ 0) (hx : x = d * s ^ 2) (hc : y ^ 2 = x ^ 3 + 4 * (n : ℚ) ^ 2 * x) :
    ∃ M e N : ℤ, IsCoprime M e ∧
      N * N = d * (M * M * (M * M)) + d * (m * m) * (e * e * (e * e)) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hmq : (d : ℚ) * m = 2 * n := by exact_mod_cast hdm
  have hM : (s.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr hs
  have hsM : s * ((s.den : ℤ) : ℚ) = s.num := by
    push_cast
    exact Rat.mul_den_eq_num s
  have hcop : IsCoprime s.num (s.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using s.reduced
  set M : ℤ := s.num
  set e : ℤ := (s.den : ℤ)
  have hX : x * (e : ℚ) ^ 2 = d * (M : ℚ) ^ 2 := by
    rw [hx, ← hsM]
    ring
  set Nq : ℚ := y * (e : ℚ) ^ 3 / (d * M) with hNq
  have hNq' : Nq * (d * M) = y * (e : ℚ) ^ 3 := by
    rw [hNq, div_mul_cancel₀ _ (mul_ne_zero hdq hM)]
  have key : Nq ^ 2 * (d * M) ^ 2 =
      ((d * (M * M * (M * M)) + d * (m * m) * (e * e * (e * e)) : ℤ) : ℚ) * (d * M) ^ 2 := by
    have h1 : Nq ^ 2 * (d * M) ^ 2 = (y * (e : ℚ) ^ 3) ^ 2 := by
      rw [← hNq']
      ring
    have h2 : (y * (e : ℚ) ^ 3) ^ 2 =
        (x * (e : ℚ) ^ 2) ^ 3 + 4 * (n : ℚ) ^ 2 * (x * (e : ℚ) ^ 2) * (e : ℚ) ^ 4 := by
      rw [mul_pow, hc]
      ring
    rw [h1, h2, hX]
    push_cast
    linear_combination (-(d : ℚ) * (M : ℚ) ^ 2 * (e : ℚ) ^ 4 * (d * m + 2 * n)) * hmq
  have hK : Nq ^ 2 = ((d * (M * M * (M * M)) + d * (m * m) * (e * e * (e * e)) : ℤ) : ℚ) :=
    mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hdq hM)) key
  refine ⟨M, e, Nq.num, hcop, ?_⟩
  have h3 := eq_num_of_sq_eq_int hK
  have h4 : ((Nq.num * Nq.num : ℤ) : ℚ) =
      ((d * (M * M * (M * M)) + d * (m * m) * (e * e * (e * e)) : ℤ) : ℚ) := by
    rw [Int.cast_mul, h3, ← hK]
    ring
  exact_mod_cast h4

/-! ## The classes of the points of `y² = x³ + b x` -/

/-- The class of a point is `1`, `[b]` (for `x = 0`) or `[x]` for a point with `x ≠ 0`. -/
theorem class_cases {b : ℚ} (P : (twoTorsionModel 0 b).toAffine.Point) :
    twoIsogenyClass 0 b P = 1 ∨ twoIsogenyClass 0 b P = rationalSquareClass b ∨
      ∃ x y : ℚ, x ≠ 0 ∧ y ^ 2 = x ^ 3 + b * x ∧
        twoIsogenyClass 0 b P = rationalSquareClass x := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    simp only [twoIsogenyClass]
    split_ifs with hx
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨x, y, hx, ?_, rfl⟩)
      have := (onCurve_iff_equation 0 b x y).mpr h.1
      unfold OnCurve at this
      linear_combination this

/-- A negative class is not in the image when `b > 0`: then `x³ + b x < 0` for `x < 0`. -/
theorem not_mem_of_neg {b c : ℚ} (hb : 0 < b) (hc : c < 0) :
    rationalSquareClass c ∉ twoIsogenyImage 0 b := by
  rintro ⟨P, hP⟩
  have hc0 : c ≠ 0 := hc.ne
  rcases class_cases P with h | h | ⟨x, y, hx, hcur, h⟩ <;> rw [h] at hP
  · obtain ⟨r, -, hr⟩ := (rationalSquareClass_eq_one_iff hc0).mp hP.symm
    nlinarith [sq_nonneg r]
  · have h1 : rationalSquareClass (b * c) = 1 := by
      rw [rationalSquareClass_mul hb.ne' hc0, hP, rationalSquareClass_mul_self]
    obtain ⟨r, -, hr⟩ := (rationalSquareClass_eq_one_iff (mul_ne_zero hb.ne' hc0)).mp h1
    nlinarith [sq_nonneg r, mul_neg_of_pos_of_neg hb hc]
  · have h1 : rationalSquareClass (x * c) = 1 := by
      rw [rationalSquareClass_mul hx hc0, hP, rationalSquareClass_mul_self]
    obtain ⟨r, hr0, hr⟩ := (rationalSquareClass_eq_one_iff (mul_ne_zero hx hc0)).mp h1
    have hr2 : 0 < r ^ 2 := by positivity
    have hxneg : x < 0 := by nlinarith
    nlinarith [sq_nonneg y, mul_neg_of_neg_of_pos hxneg (by positivity : 0 < x ^ 2 + b)]

/-- A class `[d]` whose quartic has no coprime solution is not in the image. -/
theorem not_mem_of_quartic {n d m : ℤ} (hd : d ≠ 0) (hdm : d * m = 2 * n)
    (hns : rationalSquareClass (d : ℚ) ≠ 1)
    (hq : ∀ M e N : ℤ, IsCoprime M e →
      N * N = d * (M * M * (M * M)) + d * (m * m) * (e * e * (e * e)) → False) :
    rationalSquareClass (d : ℚ) ∉ twoIsogenyImage 0 (4 * (n : ℚ) ^ 2) := by
  rintro ⟨P, hP⟩
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rcases class_cases P with h | h | ⟨x, y, hx, hcur, h⟩ <;> rw [h] at hP
  · exact hns hP.symm
  · apply hns
    rw [← hP, show (4 * (n : ℚ) ^ 2) = (2 * n) ^ 2 by ring, rationalSquareClass_square]
  · have h1 : rationalSquareClass (x * d) = 1 := by
      rw [rationalSquareClass_mul hx hd0, hP, rationalSquareClass_mul_self]
    obtain ⟨r, hr0, hr⟩ := (rationalSquareClass_eq_one_iff (mul_ne_zero hx hd0)).mp h1
    have hxs : x = d * (r / d) ^ 2 := by
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hd0)]
      linear_combination (d : ℚ) * hr
    obtain ⟨M, e, N, hMe, hN⟩ := quartic_of_point hd hdm (div_ne_zero hr0 hd0) hxs hcur
    exact hq M e N hMe hN

/-- If `[c g] = [c']` with `[g]` in the image and `[c']` not, then `[c]` is not in the image. -/
theorem not_mem_of_mul {b c g c' k : ℚ} (hb : b ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0) (hc' : c' ≠ 0)
    (hk : k ≠ 0) (hcg : c * g = c' * k ^ 2) (hgm : rationalSquareClass g ∈ twoIsogenyImage 0 b)
    (hn : rationalSquareClass c' ∉ twoIsogenyImage 0 b) :
    rationalSquareClass c ∉ twoIsogenyImage 0 b := by
  intro hcm
  rw [twoIsogenyImage_eq_subgroup 0 b hb] at hcm hgm hn
  have := Subgroup.mul_mem _ hcm hgm
  rw [← rationalSquareClass_mul hc hg, hcg, rationalSquareClass_mul_square hc' hk] at this
  exact hn this

/-- A positive integer with a prime exactly once in it is not a square. -/
theorem class_ne_one {m p : ℕ} (hp : p.Prime) (h : exactlyOnce m p = true) (hm : m ≠ 0) :
    rationalSquareClass (m : ℚ) ≠ 1 := by
  intro h1
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have := rationalSquareClass_eq_parity hp hm0 one_ne_zero (h1.trans rationalSquareClass_one.symm)
  rw [padicValRat_of_exactlyOnce hp h, padicValRat.one] at this
  simp at this

/-- The image lies in the signed-prime classes: it is the class of a product of columns. -/
theorem image_mem_mask {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) (hnd : P.Nodup) {N : ℕ}
    (hN : N ∣ P.prod ^ 2) {q : RationalSquareClasses}
    (hq : q ∈ twoIsogenyImage 0 (((N : ℤ) ^ 2 : ℤ) : ℚ)) :
    ∃ code < 2 ^ (P.length + 1), q = rationalSquareClass (maskQ (columnsZ P) code) := by
  obtain ⟨v, hv⟩ := integral_twoIsogenyImage_mem_signedPrime_range 0 ((N : ℤ) ^ 2) (primesOf P)
    (primesOf_prime hP) (primesOf_injective hnd)
    (fun p hp hd => mem_range_primesOf (mem_of_dvd_sq hP hN hp (Or.inl rfl) hd)) (by simpa using hq)
  obtain ⟨⟨code, hc⟩, rfl⟩ := (Binary.codeVector_bijective (P.length + 1)).2 v
  refine ⟨code, hc, ?_⟩
  change squareClassLinearMap _ (Binary.vector _ code) = _ at hv
  rw [squareClassLinearMap_vector P hP code] at hv
  exact (Additive.ofMul.injective hv).symm

theorem primes_1513 : ∀ p ∈ [2, 17, 89], p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

theorem primes_2329 : ∀ p ∈ [2, 17, 137], p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-! ## `n = 1513`: the image on `E'` is `{1, [3026]}` -/

theorem image_eq_1513 :
    twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) = {1, rationalSquareClass 3026} := by
  have hb : (4 * (1513 : ℚ) ^ 2) = (((3026 : ℕ) : ℤ) ^ 2 : ℤ) := by norm_num
  have : (twoTorsionModel 0 (4 * (1513 : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by norm_num) (by norm_num)
  have hg : rationalSquareClass 3026 ∈
      twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) := by
    have h := Gen.mem_image (b := 4 * (1513 : ℚ) ^ 2) (bZ := 9156676) (by norm_num) primes_1513
      (g := ⟨75650, 45783380, 7, 5, 14⟩) (by decide +kernel)
    rwa [show maskQ (columnsZ [2, 17, 89]) 14 = 3026 by norm_num [maskQ, columnsZ]] at h
  have hneg : ∀ c : ℚ, c < 0 → rationalSquareClass c ∉
      twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) :=
    fun c hc => not_mem_of_neg (by norm_num) hc
  have h2 : rationalSquareClass 2 ∉
      twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 1513) (d := 2) (m := 1513) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 2) (p := 2) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => SecondDescent.class_1513_2 M e N hMe (by linear_combination h))
    exact_mod_cast this
  have h17 : rationalSquareClass 17 ∉
      twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 1513) (d := 17) (m := 178) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 17) (p := 17) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => SecondDescent.class_1513_17 M e N hMe (by linear_combination h))
    exact_mod_cast this
  have h34 : rationalSquareClass 34 ∉
      twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 1513) (d := 34) (m := 89) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 34) (p := 2) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => SecondDescent.class_1513_34 M e N hMe (by linear_combination h))
    exact_mod_cast this
  have h89 : rationalSquareClass 89 ∉
      twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) :=
    not_mem_of_mul (k := 89) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hg h34
  have h178 : rationalSquareClass 178 ∉
      twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) :=
    not_mem_of_mul (k := 178) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hg h17
  have h1513 : rationalSquareClass 1513 ∉
      twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) :=
    not_mem_of_mul (k := 1513) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hg h2
  apply Set.Subset.antisymm
  · intro q hq
    rw [hb] at hq
    obtain ⟨code, hc, rfl⟩ := image_mem_mask primes_1513 (by decide) (N := 3026) (by norm_num) hq
    rw [← hb] at hq
    norm_num at hc
    generalize twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2) = H' at hq hneg h2 h17 h34 h89 h178 h1513
    interval_cases code <;> norm_num [maskQ, columnsZ] at hq <;> first
      | (norm_num [maskQ, columnsZ]; done)
      | exact absurd hq h2 | exact absurd hq h17 | exact absurd hq h34
      | exact absurd hq h89 | exact absurd hq h178 | exact absurd hq h1513
      | exact absurd hq (hneg _ (by norm_num))
  · rintro q (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact hg

theorem image_card_1513 : Nat.card (twoIsogenyImage 0 (4 * (1513 : ℚ) ^ 2)) = 2 ^ 1 := by
  have hg : rationalSquareClass (3026 : ℚ) ≠ 1 := by
    exact_mod_cast class_ne_one (m := 3026) (p := 2) (by norm_num) (by decide) (by norm_num)
  rw [image_eq_1513, Nat.card_coe_set_eq, Set.ncard_pair hg.symm]
  norm_num

/-! ## `n = 2329`: the image on `E'` is `{1, [274]}` -/

theorem image_eq_2329 :
    twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) = {1, rationalSquareClass 274} := by
  have hb : (4 * (2329 : ℚ) ^ 2) = (((4658 : ℕ) : ℤ) ^ 2 : ℤ) := by norm_num
  have : (twoTorsionModel 0 (4 * (2329 : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by norm_num) (by norm_num)
  have hg : rationalSquareClass 274 ∈
      twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) := by
    have h := Gen.mem_image (b := 4 * (2329 : ℚ) ^ 2) (bZ := 21696964) (by norm_num) primes_2329
      (g := ⟨79186, 108484820, 9, 17, 10⟩) (by decide +kernel)
    rwa [show maskQ (columnsZ [2, 17, 137]) 10 = 274 by norm_num [maskQ, columnsZ]] at h
  have hneg : ∀ c : ℚ, c < 0 → rationalSquareClass c ∉
      twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) :=
    fun c hc => not_mem_of_neg (by norm_num) hc
  have h2 : rationalSquareClass 2 ∉
      twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 2329) (d := 2) (m := 2329) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 2) (p := 2) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => SecondDescent.class_2329_2 M e N hMe (by linear_combination h))
    exact_mod_cast this
  have h17 : rationalSquareClass 17 ∉
      twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 2329) (d := 17) (m := 274) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 17) (p := 17) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => SecondDescent.class_2329_17 M e N hMe (by linear_combination h))
    exact_mod_cast this
  have h34 : rationalSquareClass 34 ∉
      twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 2329) (d := 34) (m := 137) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 34) (p := 2) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => SecondDescent.class_2329_34 M e N hMe (by linear_combination h))
    exact_mod_cast this
  have h137 : rationalSquareClass 137 ∉
      twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) :=
    not_mem_of_mul (k := 137) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hg h2
  have h2329 : rationalSquareClass 2329 ∉
      twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) :=
    not_mem_of_mul (k := 137) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hg h34
  have h4658 : rationalSquareClass 4658 ∉
      twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) :=
    not_mem_of_mul (k := 274) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hg h17
  apply Set.Subset.antisymm
  · intro q hq
    rw [hb] at hq
    obtain ⟨code, hc, rfl⟩ := image_mem_mask primes_2329 (by decide) (N := 4658) (by norm_num) hq
    rw [← hb] at hq
    norm_num at hc
    generalize twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2) = H' at hq hneg h2 h17 h34 h137 h2329 h4658
    interval_cases code <;> norm_num [maskQ, columnsZ] at hq <;> first
      | (norm_num [maskQ, columnsZ]; done)
      | exact absurd hq h2 | exact absurd hq h17 | exact absurd hq h34
      | exact absurd hq h137 | exact absurd hq h2329 | exact absurd hq h4658
      | exact absurd hq (hneg _ (by norm_num))
  · rintro q (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact hg

theorem image_card_2329 : Nat.card (twoIsogenyImage 0 (4 * (2329 : ℚ) ^ 2)) = 2 ^ 1 := by
  have hg : rationalSquareClass (274 : ℚ) ≠ 1 := by
    exact_mod_cast class_ne_one (m := 274) (p := 2) (by norm_num) (by decide) (by norm_num)
  rw [image_eq_2329, Nat.card_coe_set_eq, Set.ncard_pair hg.symm]
  norm_num

/-! ## The ranks -/

/-- `E_1513` has rank exactly 2. -/
theorem hasExactRank_E1513 : HasExactRank (twoTorsionModel 0 (-(1513 : ℚ) ^ 2)) 2 := by
  have : (twoTorsionModel 0 (-(1513 : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by norm_num) (by norm_num)
  have cE := image_card_of_checkSide (b := -(1513 : ℚ) ^ 2) (N := 1513)
    (bZ := -((1513 * 1513 : ℕ) : ℤ)) (by norm_num) (Or.inr (by norm_num))
    (P := [17, 89]) (valid := validE 1513 [17, 89]) (fun hP r hv => validE_sound hP hv)
    (rows := [.charVal 17 false, .charVal 89 false, .two])
    (gens := [⟨-1513, 0, 1, 1, 7⟩, ⟨0, 0, 1, 1513, 1⟩, ⟨-1088, 34680, 1, 8, 3⟩])
    (by decide +kernel)
  refine hasExactRank_of_twoIsogeny_image_cardinalities 0 (-(1513 : ℚ) ^ 2) 2 3 1 ⟨cE, ?_⟩ rfl
  have h1 : (-2 * (0 : ℚ)) = 0 := by ring
  have h2 : ((0 : ℚ) ^ 2 - 4 * -(1513 : ℚ) ^ 2) = 4 * (1513 : ℚ) ^ 2 := by ring
  rw [h1, h2]
  exact image_card_1513

/-- `E_2329` has rank exactly 2. -/
theorem hasExactRank_E2329 : HasExactRank (twoTorsionModel 0 (-(2329 : ℚ) ^ 2)) 2 := by
  have : (twoTorsionModel 0 (-(2329 : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by norm_num) (by norm_num)
  have cE := image_card_of_checkSide (b := -(2329 : ℚ) ^ 2) (N := 2329)
    (bZ := -((2329 * 2329 : ℕ) : ℤ)) (by norm_num) (Or.inr (by norm_num))
    (P := [17, 137]) (valid := validE 2329 [17, 137]) (fun hP r hv => validE_sound hP hv)
    (rows := [.charVal 17 false, .charVal 137 false, .two])
    (gens := [⟨-2329, 0, 1, 1, 7⟩, ⟨0, 0, 1, 2329, 1⟩, ⟨-272, 38148, 1, 4, 3⟩])
    (by decide +kernel)
  refine hasExactRank_of_twoIsogeny_image_cardinalities 0 (-(2329 : ℚ) ^ 2) 2 3 1 ⟨cE, ?_⟩ rfl
  have h1 : (-2 * (0 : ℚ)) = 0 := by ring
  have h2 : ((0 : ℚ) ^ 2 - 4 * -(2329 : ℚ) ^ 2) = 4 * (2329 : ℚ) ^ 2 := by ring
  rw [h1, h2]
  exact image_card_2329

end CongruentNumberCurves.RankV2.ExactRankSha

namespace CongruentNumberCurves

open CongruentNumberCurves.RankV2

theorem rank_E1513 : Module.rank ℤ (E (1513 : ℚ)).Point = 2 :=
  rank_E_eq_of_scale 1513 1 (by norm_num) (by norm_num) (by norm_num)
    ExactRankSha.hasExactRank_E1513

theorem rank_E2329 : Module.rank ℤ (E (2329 : ℚ)).Point = 2 :=
  rank_E_eq_of_scale 2329 1 (by norm_num) (by norm_num) (by norm_num)
    ExactRankSha.hasExactRank_E2329

end CongruentNumberCurves
