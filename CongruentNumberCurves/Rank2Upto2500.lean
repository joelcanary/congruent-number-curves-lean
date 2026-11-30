/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
The points used come from the LMFDB congruent-number data of Randall L. Rathbun (CC BY-SA 4.0); the definition
`congruentNumber` is from google-deepmind/formal-conjectures (Apache License 2.0, see LICENSES/Apache-2.0.txt).
-/

module

public import CongruentNumberCurves.Rank

/-!
# Certified lower bounds for the rank
-/

@[expose] public section

open WeierstrassCurve

namespace CongruentNumberCurves

/-- `E_2009` has rank at least 2: `P₁ = (-441, 41160)`, `P₂ = (41209, 8355480)`. -/
theorem two_le_rank_E2009 : 2 ≤ Module.rank ℤ (E (2009 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2009) (x₁ := (-441 : ℚ)) (y₁ := (41160 : ℚ)) (x₂ := (41209 : ℚ)) (y₂ := (8355480 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (64288) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (50225) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (39200) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (885969) 400 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (323049209) 135424 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (867182841) 160801 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩

/-- `E_2020` has rank at least 2: `P₁ = (-400, 39600)`, `P₂ = (-112896/169, 108249792/2197)`. -/
theorem two_le_rank_E2020 : 2 ≤ Module.rank ℤ (E (2020 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2020) (x₁ := (-400 : ℚ)) (y₁ := (39600 : ℚ)) (x₂ := (-112896 / 169 : ℚ)) (y₂ := (108249792 / 2197 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (8181) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (244420) 81 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (28846105) 7056 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (229409380) 57121 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (126405) 361 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (640277380) 25281 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2034` has rank at least 2: `P₁ = (-882, 54432)`, `P₂ = (58482, 14134176)`. -/
theorem two_le_rank_E2034 : 2 ≤ Module.rank ℤ (E (2034 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2034) (x₁ := (-882 : ℚ)) (y₁ := (54432 : ℚ)) (x₂ := (58482 : ℚ)) (y₂ := (14134176 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (229842) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (82377) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (58482) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1709577) 784 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (11212425) 10816 (by norm_num [Tr]) (by norm_num) 17 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12269314) 1225 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩

/-- `E_2035` has rank at least 2: `P₁ = (6875, 544500)`, `P₂ = (-1936, 27588)`. -/
theorem two_le_rank_E2035 : 2 ≤ Module.rank ℤ (E (2035 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2035) (x₁ := (6875 : ℚ)) (y₁ := (544500 : ℚ)) (x₂ := (-1936 : ℚ)) (y₂ := (27588 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (6875) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14985) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1665) 16 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (734635) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (135531) 49 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (53465) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_2056` has rank at least 2: `P₁ = (-256, 32640)`, `P₂ = (-4066952/5329, 20516877312/389017)`. -/
theorem two_le_rank_E2056 : 2 ≤ Module.rank ℤ (E (2056 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2056) (x₁ := (-256 : ℚ)) (y₁ := (32640 : ℚ)) (x₂ := (-4066952 / 5329 : ℚ)) (y₂ := (20516877312 / 389017 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (57825) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (594184) 225 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2815800968) 508369 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (241312977) 53824 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (20874148488) 8059921 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (601465871153) 33616804 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2059` has rank at least 2: `P₁ = (867941/49, 803121360/343)`, `P₂ = (5188941/49, 11817782460/343)`. -/
theorem two_le_rank_E2059 : 2 ≤ Module.rank ℤ (E (2059 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2059) (x₁ := (867941 / 49 : ℚ)) (y₁ := (803121360 / 343 : ℚ)) (x₂ := (5188941 / 49 : ℚ)) (y₂ := (11817782460 / 343 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (867941) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (34393536) 13225 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5188941) 49 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6475484) 3025 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (34013781) 4900 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3847630651) 1172889 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2113` has rank at least 2: `P₁ = (14938225/5041, 40479907440/357911)`, `P₂ = (-10774990070784/9981009025, 59510910280367055264/997152706642625)`. -/
theorem two_le_rank_E2113 : 2 ≤ Module.rank ℤ (E (2113 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2113) (x₁ := (14938225 / 5041 : ℚ)) (y₁ := (40479907440 / 357911 : ℚ)) (x₂ := (-10774990070784 / 9981009025 : ℚ)) (y₂ := (59510910280367055264 / 997152706642625 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (4286592) 5041 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (27035684977) 2143296 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (21795345663973633) 10774990070784 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (67330453703106817) 10314881999041 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (587545380527554808622324864) 1177004654330748770506225 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2780783524864649556390815857) 139031088624598866214464 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2130` has rank at least 2: `P₁ = (3750, 189000)`, `P₂ = (5070, 327600)`. -/
theorem two_le_rank_E2130 : 2 ≤ Module.rank ℤ (E (2130 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2130) (x₁ := (3750 : ℚ)) (y₁ := (189000 : ℚ)) (x₂ := (5070 : ℚ)) (y₂ := (327600 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3750) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (69580) 9 (by norm_num [Tr]) (by norm_num) 19 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5070) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (255600) 49 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2205) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (123114) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2139` has rank at least 2: `P₁ = (-1587, 57132)`, `P₂ = (3100, 124930)`. -/
theorem two_le_rank_E2139 : 2 ≤ Module.rank ℤ (E (2139 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2139) (x₁ := (-1587 : ℚ)) (y₁ := (57132 : ℚ)) (x₂ := (3100 : ℚ)) (y₂ := (124930 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2883) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (57753) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3100) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11661) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (171957) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3182832) 361 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2145` has rank at least 2: `P₁ = (2695, 84700)`, `P₂ = (-1911, 42588)`. -/
theorem two_le_rank_E2145 : 2 ≤ Module.rank ℤ (E (2145 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2145) (x₁ := (2695 : ℚ)) (y₁ := (84700 : ℚ)) (x₂ := (-1911 : ℚ)) (y₂ := (42588 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2695) 1 (by norm_num [Tr]) (by norm_num) 29 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (18876) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (117975) 49 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (37180) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (105105) 16 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2080) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide)))⟩

/-- `E_2154` has rank at least 2: `P₁ = (2178, 15048)`, `P₂ = (5312886/2209, 5447938320/103823)`. -/
theorem two_le_rank_E2154 : 2 ≤ Module.rank ℤ (E (2154 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2154) (x₁ := (2178 : ℚ)) (y₁ := (15048 : ℚ)) (x₂ := (5312886 / 2209 : ℚ)) (y₂ := (5447938320 / 103823 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2178) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (388797) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5312886) 2209 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1807757424) 46225 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (212386188) 9409 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (27840829822) 10673289 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2170` has rank at least 2: `P₁ = (2205, 18375)`, `P₂ = (2366, 45864)`. -/
theorem two_le_rank_E2170 : 2 ≤ Module.rank ℤ (E (2170 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2170) (x₁ := (2205 : ℚ)) (y₁ := (18375 : ℚ)) (x₂ := (2366 : ℚ)) (y₂ := (45864 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2205) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (271250) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2366) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (50220) 1 (by norm_num [Tr]) (by norm_num) 19 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (13003270) 529 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (219343600) 84681 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2176` has rank at least 2: `P₁ = (-128, 24576)`, `P₂ = (-1024, 61440)`. -/
theorem two_le_rank_E2176 : 2 ≤ Module.rank ℤ (E (2176 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2176) (x₁ := (-128 : ℚ)) (y₁ := (24576 : ℚ)) (x₂ := (-1024 : ℚ)) (y₂ := (61440 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (36992) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2448) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2448) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (54400) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (139392) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (16337) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2184` has rank at least 2: `P₁ = (-168, 28224)`, `P₂ = (-2028, 36504)`. -/
theorem two_le_rank_E2184 : 2 ≤ Module.rank ℤ (E (2184 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2184) (x₁ := (-168 : ℚ)) (y₁ := (28224 : ℚ)) (x₂ := (-2028 : ℚ)) (y₂ := (36504 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (28392) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2548) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2352) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (58968) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2129400) 961 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (302016) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2192` has rank at least 2: `P₁ = (-50176/25, 4935168/125)`, `P₂ = (-608400/289, 137679360/4913)`. -/
theorem two_le_rank_E2192 : 2 ≤ Module.rank ℤ (E (2192 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2192) (x₁ := (-50176 / 25 : ℚ)) (y₁ := (4935168 / 125 : ℚ)) (x₂ := (-608400 / 289 : ℚ)) (y₂ := (137679360 / 4913 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (39593) 196 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14381712) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (3437056) 38025 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5316833) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (34345472) 2209 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (188502273) 67081 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2195` has rank at least 2: `P₁ = (2645, 75900)`, `P₂ = (1022593005/58081, 32445362287800/13997521)`. -/
theorem two_le_rank_E2195 : 2 ≤ Module.rank ℤ (E (2195 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2195) (x₁ := (2645 : ℚ)) (y₁ := (75900 : ℚ)) (x₂ := (1022593005 / 58081 : ℚ)) (y₂ := (32445362287800 / 13997521 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2645) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (212476) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1022593005) 58081 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (252442735600) 89510521 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (7069928045) 684240964 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1321779726642195) 1413985609 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2201` has rank at least 2: `P₁ = (-93775/64, 32188695/512)`, `P₂ = (2555201401/638401, 107880262449960/510082399)`. -/
theorem two_le_rank_E2201 : 2 ≤ Module.rank ℤ (E (2201 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2201) (x₁ := (-93775 / 64 : ℚ)) (y₁ := (32188695 / 512 : ℚ)) (x₂ := (2555201401 / 638401 : ℚ)) (y₂ := (107880262449960 / 510082399 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (10001344) 3025 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (537399) 49 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1150080800) 638401 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4358334363201) 575040400 (by norm_num [Tr]) (by norm_num) 29 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1634238544800799) 606674305449 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (47895624049904) 2190708025 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_2208` has rank at least 2: `P₁ = (-92, 21160)`, `P₂ = (2592, 69120)`. -/
theorem two_le_rank_E2208 : 2 ≤ Module.rank ℤ (E (2208 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2208) (x₁ := (-92 : ℚ)) (y₁ := (21160 : ℚ)) (x₂ := (2592 : ℚ)) (y₂ := (69120 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (52992) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2400) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2592) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (27600) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2738656) 1225 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (355008) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2244` has rank at least 2: `P₁ = (-68, 18496)`, `P₂ = (-1088, 64736)`. -/
theorem two_le_rank_E2244 : 2 ≤ Module.rank ℤ (E (2244 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2244) (x₁ := (-68 : ℚ)) (y₁ := (18496 : ℚ)) (x₂ := (-1088 : ℚ)) (y₂ := (64736 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (74052) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9537) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (18513) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6468) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (8704) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (202521) 16 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2249` has rank at least 2: `P₁ = (-676, 55770)`, `P₂ = (-472105984/319225, 11752207244064/180362125)`. -/
theorem two_le_rank_E2249 : 2 ≤ Module.rank ℤ (E (2249 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2249) (x₁ := (-676 : ℚ)) (y₁ := (55770 : ℚ)) (x₂ := (-472105984 / 319225 : ℚ)) (y₂ := (11752207244064 / 180362125 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (20933) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (506025) 121 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (552874011209) 472105984 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2676406727241) 245831041 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (4535660423125) 106337296836 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (83531462135321369) 348896955625 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2257` has rank at least 2: `P₁ = (7295401/625, 19333012524/15625)`, `P₂ = (-665856/625, 1014763728/15625)`. -/
theorem two_le_rank_E2257 : 2 ≤ Module.rank ℤ (E (2257 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2257) (x₁ := (7295401 / 625 : ℚ)) (y₁ := (19333012524 / 15625 : ℚ)) (x₂ := (-665856 / 625 : ℚ)) (y₂ := (1014763728 / 15625 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (5884776) 625 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (265533793) 79524 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1680943633) 665856 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4686617617) 744769 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (9529449768) 74839801 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6426091762417) 78110244 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2273` has rank at least 2: `P₁ = (3045025/961, 3702024480/29791)`, `P₂ = (-506238937190018843429025/222978776445666784321, 17421793711909145065119449896860240/3329624757076087484067927094369)`. -/
theorem two_le_rank_E2273 : 2 ≤ Module.rank ℤ (E (2273 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2273) (x₁ := (3045025 / 961 : ℚ)) (y₁ := (3702024480 / 29791 : ℚ)) (x₂ := (-506238937190018843429025 / 222978776445666784321 : ℚ)) (y₂ := (17421793711909145065119449896860240 / 3329624757076087484067927094369 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (860672) 961 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5943188097) 430336 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1345210658141534417017984) 506238937190018843429025 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1151353709561983598322682817) 295910835490878666304 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (48410632493629948445296685316717881537) 4817252499446281577322939842529856 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (70309862356112744495806769840858606913) 21298122522494477978573112765823969 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2282` has rank at least 2: `P₁ = (66654/25, 8898792/125)`, `P₂ = (-94178/121, 79656360/1331)`. -/
theorem two_le_rank_E2282 : 2 ≤ Module.rank ℤ (E (2282 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2282) (x₁ := (66654 / 25 : ℚ)) (y₁ := (8898792 / 125 : ℚ)) (x₂ := (-94178 / 121 : ℚ)) (y₂ := (79656360 / 1331 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (66654) 25 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1440268) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6429698) 961 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (15089725) 3249 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (47611648) 17161 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12396150) 529 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩

/-- `E_2298` has rank at least 2: `P₁ = (5202, 336600)`, `P₂ = (2142126150/418609, 88585080529680/270840023)`. -/
theorem two_le_rank_E2298 : 2 ≤ Module.rank ℤ (E (2298 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2298) (x₁ := (5202 : ℚ)) (y₁ := (336600 : ℚ)) (x₂ := (2142126150 / 418609 : ℚ)) (y₂ := (88585080529680 / 270840023 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5202) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (718125) 121 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2142126150) 418609 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (594433164528) 98346889 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (44594922252) 19298449 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11355025444894) 13727025 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2306` has rank at least 2: `P₁ = (722402/49, 606442656/343)`, `P₂ = (-2836099298/1540081, 113835971047296/1911240521)`. -/
theorem two_le_rank_E2306 : 2 ≤ Module.rank ℤ (E (2306 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2306) (x₁ := (722402 / 49 : ℚ)) (y₁ := (606442656 / 343 : ℚ)) (x₂ := (-2836099298 / 1540081 : ℚ)) (y₂ := (113835971047296 / 1911240521 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (722402) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (240802897) 76176 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4094795084258) 1418049649 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1841204393713) 89415936 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (74727139739015217697) 4281418089957628944 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (39641254741247199814850) 64811049209900449 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_2313` has rank at least 2: `P₁ = (308025/49, 158960880/343)`, `P₂ = (-1029447225/485809, 14452027555680/338608873)`. -/
theorem two_le_rank_E2313 : 2 ≤ Module.rank ℤ (E (2313 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2313) (x₁ := (308025 / 49 : ℚ)) (y₁ := (158960880 / 343 : ℚ)) (x₂ := (-1029447225 / 485809 : ℚ)) (y₂ := (14452027555680 / 338608873 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (194688) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (54145017) 10816 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2690761216) 12709225 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (276676362297) 5234944 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (125328334473) 138109504 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (764222899977) 54184321 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2320` has rank at least 2: `P₁ = (-1600, 67200)`, `P₂ = (-2304, 13056)`. -/
theorem two_le_rank_E2320 : 2 ≤ Module.rank ℤ (E (2320 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2320) (x₁ := (-1600 : ℚ)) (y₁ := (67200 : ℚ)) (x₂ := (-2304 : ℚ)) (y₂ := (13056 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1044) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (113680) 9 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (145) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (670480) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (907380) 121 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (170383120) 45369 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2329` has rank at least 2: `P₁ = (-272, 38148)`, `P₂ = (2873, 90168)`. -/
theorem two_le_rank_E2329 : 2 ≤ Module.rank ℤ (E (2329 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2329) (x₁ := (-272 : ℚ)) (y₁ := (38148 : ℚ)) (x₂ := (2873 : ℚ)) (y₂ := (90168 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (319073) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (356337) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2873) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (356337) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (17536) 11025 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (436661881) 64 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_2337` has rank at least 2: `P₁ = (-912, 64980)`, `P₂ = (157676497225/61763881, 25199134216624160/485402340779)`. -/
theorem two_le_rank_E2337 : 2 ≤ Module.rank ℤ (E (2337 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2337) (x₁ := (-912 : ℚ)) (y₁ := (64980 : ℚ)) (x₂ := (157676497225 / 61763881 : ℚ)) (y₂ := (25199134216624160 / 485402340779 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (95817) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (133209) 25 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (13334307328) 61763881 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8607532582977) 162613504 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (232276398298977) 69181098529 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8076028824005625) 619299745936 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩

/-- `E_2340` has rank at least 2: `P₁ = (-900, 64800)`, `P₂ = (-576, 54432)`. -/
theorem two_le_rank_E2340 : 2 ≤ Module.rank ℤ (E (2340 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2340) (x₁ := (-900 : ℚ)) (y₁ := (64800 : ℚ)) (x₂ := (-576 : ℚ)) (y₂ := (54432 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (3744) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5265) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (28665) 4 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (189540) 49 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (160) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (70785) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2379` has rank at least 2: `P₁ = (-1296, 71820)`, `P₂ = (93025/4, 28223785/8)`. -/
theorem two_le_rank_E2379 : 2 ≤ Module.rank ℤ (E (2379 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2379) (x₁ := (-1296 : ℚ)) (y₁ := (71820 : ℚ)) (x₂ := (93025 / 4 : ℚ)) (y₂ := (28223785 / 8 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (286273) 144 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2914275) 361 (by norm_num [Tr]) (by norm_num) 23 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (83509) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3999099) 1369 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (555180925) 2137444 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1962700524291) 42706225 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_2385` has rank at least 2: `P₁ = (-2025, 56700)`, `P₂ = (7225, 579700)`. -/
theorem two_le_rank_E2385 : 2 ≤ Module.rank ℤ (E (2385 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2385) (x₁ := (-2025 : ℚ)) (y₁ := (56700 : ℚ)) (x₂ := (7225 : ℚ)) (y₂ := (579700 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (424) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (116865) 4 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (4840) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2291985) 484 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (15391465) 33856 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1591961265) 58081 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_2408` has rank at least 2: `P₁ = (-392, 47040)`, `P₂ = (-277207/121, 47243595/1331)`. -/
theorem two_le_rank_E2408 : 2 ≤ Module.rank ℤ (E (2408 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2408) (x₁ := (-392 : ℚ)) (y₁ := (47040 : ℚ)) (x₂ := (-277207 / 121 : ℚ)) (y₂ := (47243595 / 1331 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14792) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (30100) 9 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (100230592) 39601 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (27941400) 289 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (11491704) 4225 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (66544048) 1681 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2418` has rank at least 2: `P₁ = (-507, 53235)`, `P₂ = (249600/49, 109755360/343)`. -/
theorem two_le_rank_E2418 : 2 ≤ Module.rank ℤ (E (2418 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2418) (x₁ := (-507 : ℚ)) (y₁ := (53235 : ℚ)) (x₂ := (249600 / 49 : ℚ)) (y₂ := (109755360 / 343 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11532) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (181350) 49 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (249600) 49 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11410542) 1681 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12005773) 4761 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (141107226) 1225 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩

/-- `E_2434` has rank at least 2: `P₁ = (-1922, 65472)`, `P₂ = (19443436008347077691778/1544221290286338049, 2660047498961338563959662752905472/1918952848945801876341049343)`. -/
theorem two_le_rank_E2434 : 2 ≤ Module.rank ℤ (E (2434 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2434) (x₁ := (-1922 : ℚ)) (y₁ := (65472 : ℚ)) (x₂ := (19443436008347077691778 / 1544221290286338049 : ℚ)) (y₂ := (2660047498961338563959662752905472 / 1918952848945801876341049343 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2962178) 961 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1325313) 64 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (19443436008347077691778) 1544221290286338049 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7059229988844049455051137) 1960600173473766360064 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (95126130239083242415348916673) 2014149375975944256967411264 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (19800010584979959770665413899650) 78164445553889270678183169 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_2436` has rank at least 2: `P₁ = (-1764, 70560)`, `P₂ = (-87, 22707)`. -/
theorem two_le_rank_E2436 : 2 ≤ Module.rank ℤ (E (2436 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2436) (x₁ := (-1764 : ℚ)) (y₁ := (70560 : ℚ)) (x₂ := (-87 : ℚ)) (y₂ := (22707 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (928) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (15225) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (68208) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (23548) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (4928028) 1849 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (54208) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2464` has rank at least 2: `P₁ = (-1568, 75264)`, `P₂ = (5600, 376320)`. -/
theorem two_le_rank_E2464 : 2 ≤ Module.rank ℤ (E (2464 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2464) (x₁ := (-1568 : ℚ)) (y₁ := (75264 : ℚ)) (x₂ := (5600 : ℚ)) (y₂ := (376320 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3872) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11088) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5600) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6336) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (216832) 81 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (59488) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2465` has rank at least 2: `P₁ = (-289, 41616)`, `P₂ = (-784, 65436)`. -/
theorem two_le_rank_E2465 : 2 ≤ Module.rank ℤ (E (2465 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2465) (x₁ := (-289 : ℚ)) (y₁ := (41616 : ℚ)) (x₂ := (-784 : ℚ)) (y₂ := (65436 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (18560) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (199665) 64 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (4143665) 784 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8008785) 1681 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1005856) 1089 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (462160385) 29584 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

end CongruentNumberCurves
