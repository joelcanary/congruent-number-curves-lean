/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.Basic
public import CongruentNumberCurves.RankV2.Scale
public import CongruentNumberCurves.RankV2.ExactRankSD
public import CongruentNumberCurves.RankV2.HardPrimes.P577.ClassDp
public import CongruentNumberCurves.RankV2.HardPrimes.P577.ClassD2p
public import CongruentNumberCurves.RankV2.HardPrimes.P577.ClassD2

/-! # The rank of `E_577` is 0, and 577 is not a congruent number (written by `gen_rank.py`)

For `n = 577` the local conditions of the 2-isogeny descent leave the classes `2`, `577` and `1154` on
`E' : y² = x³ + 4·577²·x`. Each class `d` is excluded by showing that its quartic `N² = d·M⁴ + d·m²·e⁴` has no
solution with `M, e` coprime (`ClassDp`, `ClassD2p`, `ClassD2`). On `E` the image is the 2-torsion, so the rank of
`E_577(ℚ)` is 0 and, by `congruentNumber_iff_rank`, `577` is not a congruent number. Neither the conjecture of Birch
and Swinnerton-Dyer nor Tunnell's theorem is used.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes.P577

open RankCertificates CongruentNumberCurves.RankV2 CongruentNumberCurves.RankV2.ExactRankSha
open CongruentNumberCurves.RankV2.SecondDescent

theorem primes : ∀ p ∈ [2, 577], p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

set_option maxHeartbeats 1000000 in
/-- On `E'` the image is `{1}`. -/
theorem image_eq : twoIsogenyImage 0 (4 * (577 : ℚ) ^ 2) = {1} := by
  have hb : (4 * (577 : ℚ) ^ 2) = (((1154 : ℕ) : ℤ) ^ 2 : ℤ) := by norm_num
  have hneg : ∀ c : ℚ, c < 0 → rationalSquareClass c ∉ twoIsogenyImage 0 (4 * (577 : ℚ) ^ 2) :=
    fun c hc => not_mem_of_neg (by norm_num) hc
  have h2 : rationalSquareClass 2 ∉ twoIsogenyImage 0 (4 * (577 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 577) (d := 2) (m := 577) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 2) (p := 2) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => D2.no_quart_d2 hMe (N := N) (by linear_combination h))
    exact_mod_cast this
  have hp : rationalSquareClass 577 ∉ twoIsogenyImage 0 (4 * (577 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 577) (d := 577) (m := 2) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 577) (p := 577) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => no_quart_dp hMe (N := N) (by linear_combination h))
    exact_mod_cast this
  have h2p : rationalSquareClass 1154 ∉ twoIsogenyImage 0 (4 * (577 : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := 577) (d := 1154) (m := 1) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := 1154) (p := 2) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => D2p.no_quart_d2p hMe (N := N) (by linear_combination h))
    exact_mod_cast this
  apply Set.Subset.antisymm
  · intro q hq
    rw [hb] at hq
    obtain ⟨code, hc, rfl⟩ := image_mem_mask primes (by decide) (N := 1154) (by norm_num) hq
    rw [← hb] at hq
    norm_num at hc
    generalize twoIsogenyImage 0 (4 * (577 : ℚ) ^ 2) = H' at hq hneg h2 hp h2p
    interval_cases code <;> norm_num [maskQ, columnsZ] at hq <;> first
      | (norm_num [maskQ, columnsZ]; done)
      | exact absurd hq h2 | exact absurd hq hp | exact absurd hq h2p
      | exact absurd hq (hneg _ (by norm_num))
  · rintro q rfl
    exact ⟨0, rfl⟩

/-- `E_577` has rank 0. -/
theorem hasExactRank_E : HasExactRank (twoTorsionModel 0 (-(577 : ℚ) ^ 2)) 0 := by
  have : (twoTorsionModel 0 (-(577 : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by norm_num) (by norm_num)
  have cE := image_card_of_checkSide (b := -(577 : ℚ) ^ 2) (N := 577)
    (bZ := -((577 * 577 : ℕ) : ℤ)) (by norm_num) (Or.inr (by norm_num))
    (P := [577]) (valid := validE 577 [577]) (fun hP r hv => validE_sound hP hv)
    (rows := [.charVal 577 false, .two])
    (gens := [⟨-577, 0, 1, 1, 3⟩, ⟨0, 0, 1, 577, 1⟩])
    (by decide +kernel)
  refine hasExactRank_of_twoIsogeny_image_cardinalities 0 (-(577 : ℚ) ^ 2) 0 2 0 ⟨cE, ?_⟩ rfl
  have h1 : (-2 * (0 : ℚ)) = 0 := by ring
  have h2 : ((0 : ℚ) ^ 2 - 4 * -(577 : ℚ) ^ 2) = 4 * (577 : ℚ) ^ 2 := by ring
  rw [h1, h2, image_eq]
  simp

end CongruentNumberCurves.RankV2.HardPrimes.P577

namespace CongruentNumberCurves

open RankCertificates CongruentNumberCurves.RankV2

/-- **The rank of `E_577(ℚ)` is 0.** -/
theorem rank_E577 : Module.rank ℤ (E (577 : ℚ)).Point = 0 :=
  rank_E_eq_of_scale 577 1 (by norm_num) (by norm_num) (by norm_num) HardPrimes.P577.hasExactRank_E

/-- **577 is not a congruent number**, without the Birch and Swinnerton-Dyer conjecture or Tunnell's
theorem. -/
theorem not_congruentNumber_577 : ¬congruentNumber 577 := by
  rw [congruentNumber_iff_rank (by norm_num)]
  exact fun h => h (by exact_mod_cast rank_E577)

end CongruentNumberCurves
