/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.Basic
public import CongruentNumberCurves.RankV2.Scale
public import CongruentNumberCurves.RankV2.ExactRankSD
public import CongruentNumberCurves.RankV2.Rank113.ClassD113
public import CongruentNumberCurves.RankV2.Rank113.ClassD2
public import CongruentNumberCurves.RankV2.Rank113.ClassD226

/-! # The rank of `E_113` is 0, and 113 is not a congruent number

For `n = 113` the local conditions of the 2-isogeny descent leave the classes `2`, `113` and `226` on
`E' : y² = x³ + 4·113²·x`, and a second descent over `ℚ` alone does not exclude all of them. Each class
`d` is excluded here by showing that its quartic `N² = d·M⁴ + d·m²·e⁴` has no solution with `M, e`
coprime:

* `d = 113` (`ClassD113`): the conic is parametrized from `(7, 8)`; a square-class argument over `ℤ`
  (classes `±1, ±2, ±113, ±226`) and a check modulo `32` by the kernel;
* `d = 2` and `d = 226` (`ClassD2`, `ClassD226`): besides the rational cone, a cone over the Gaussian
  integers, with the square classes of `ℤ[i]` built from the units, `1 + i`, `7 + 8i` and `7 − 8i`
  (`ClassLemma`, `ConeDet`), and a check modulo `113²` (`d = 2`) or `64` (`d = 226`) by the kernel.

On `E` the image is the 2-torsion, so the rank of `E_113(ℚ)` is 0 and, by `congruentNumber_iff_rank`,
`113` is not a congruent number. Neither the conjecture of Birch and Swinnerton-Dyer nor Tunnell's
theorem is used.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.Class113

open RankCertificates CongruentNumberCurves.RankV2 CongruentNumberCurves.RankV2.ExactRankSha
open CongruentNumberCurves.RankV2.SecondDescent

theorem primes_113 : ∀ p ∈ [2, 113], p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

set_option maxHeartbeats 1000000 in
/-- On `E'` the image is `{1}`. -/
theorem image_eq_113 : twoIsogenyImage 0 (4 * (113 : ℚ) ^ 2) = {1} := by
  have hb : (4 * (113 : ℚ) ^ 2) = (((226 : ℕ) : ℤ) ^ 2 : ℤ) := by norm_num
  have hneg : ∀ c : ℚ, c < 0 → rationalSquareClass c ∉ twoIsogenyImage 0 (4 * (113 : ℚ) ^ 2) :=
    fun c hc => not_mem_of_neg (by norm_num) hc
  have h2 : rationalSquareClass 2 ∉ twoIsogenyImage 0 (4 * (113 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 113) (d := 2) (m := 113) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 2) (p := 2) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => g2_class2 M e N hMe (by linear_combination h))
    exact_mod_cast this
  have h113 : rationalSquareClass 113 ∉ twoIsogenyImage 0 (4 * (113 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 113) (d := 113) (m := 2) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 113) (p := 113) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => no_quart113_d113 hMe (N := N) (by linear_combination h))
    exact_mod_cast this
  have h226 : rationalSquareClass 226 ∉ twoIsogenyImage 0 (4 * (113 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 113) (d := 226) (m := 1) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 226) (p := 2) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => g226_class226 M e N hMe (by linear_combination h))
    exact_mod_cast this
  apply Set.Subset.antisymm
  · intro q hq
    rw [hb] at hq
    obtain ⟨code, hc, rfl⟩ := image_mem_mask primes_113 (by decide) (N := 226) (by norm_num) hq
    rw [← hb] at hq
    norm_num at hc
    generalize twoIsogenyImage 0 (4 * (113 : ℚ) ^ 2) = H' at hq hneg h2 h113 h226
    interval_cases code <;> norm_num [maskQ, columnsZ] at hq <;> first
      | (norm_num [maskQ, columnsZ]; done)
      | exact absurd hq h2 | exact absurd hq h113 | exact absurd hq h226
      | exact absurd hq (hneg _ (by norm_num))
  · rintro q rfl
    exact ⟨0, rfl⟩

/-- `E_113` has rank 0. -/
theorem hasExactRank_E113 : HasExactRank (twoTorsionModel 0 (-(113 : ℚ) ^ 2)) 0 := by
  have : (twoTorsionModel 0 (-(113 : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by norm_num) (by norm_num)
  have cE := image_card_of_checkSide (b := -(113 : ℚ) ^ 2) (N := 113)
    (bZ := -((113 * 113 : ℕ) : ℤ)) (by norm_num) (Or.inr (by norm_num))
    (P := [113]) (valid := validE 113 [113]) (fun hP r hv => validE_sound hP hv)
    (rows := [.charVal 113 false, .two])
    (gens := [⟨-113, 0, 1, 1, 3⟩, ⟨0, 0, 1, 113, 1⟩])
    (by decide +kernel)
  refine hasExactRank_of_twoIsogeny_image_cardinalities 0 (-(113 : ℚ) ^ 2) 0 2 0 ⟨cE, ?_⟩ rfl
  have h1 : (-2 * (0 : ℚ)) = 0 := by ring
  have h2 : ((0 : ℚ) ^ 2 - 4 * -(113 : ℚ) ^ 2) = 4 * (113 : ℚ) ^ 2 := by ring
  rw [h1, h2, image_eq_113]
  simp

end CongruentNumberCurves.RankV2.Class113

namespace CongruentNumberCurves

open RankCertificates CongruentNumberCurves.RankV2

/-- **The rank of `E_113(ℚ)` is 0.** -/
theorem rank_E113 : Module.rank ℤ (E (113 : ℚ)).Point = 0 :=
  rank_E_eq_of_scale 113 1 (by norm_num) (by norm_num) (by norm_num) Class113.hasExactRank_E113

/-- **113 is not a congruent number**, without the Birch and Swinnerton-Dyer conjecture or Tunnell's
theorem. -/
theorem not_congruentNumber_113 : ¬congruentNumber 113 := by
  rw [congruentNumber_iff_rank (by norm_num)]
  exact fun h => h (by exact_mod_cast rank_E113)

end CongruentNumberCurves
