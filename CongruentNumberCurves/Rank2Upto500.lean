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

/-- `E_34` has rank at least 2: `P₁ = (-2, 48)`, `P₂ = (-16, 120)`. -/
theorem two_le_rank_E34 : 2 ≤ Module.rank ℤ (E (34 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 34) (x₁ := (-2 : ℚ)) (y₁ := (48 : ℚ)) (x₂ := (-16 : ℚ)) (y₂ := (120 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (578) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (153) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (153) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (850) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2178) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (16337) 64 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_41` has rank at least 2: `P₁ = (-9, 120)`, `P₂ = (841, 24360)`. -/
theorem two_le_rank_E41 : 2 ≤ Module.rank ℤ (E (41 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 41) (x₁ := (-9 : ℚ)) (y₁ := (120 : ℚ)) (x₂ := (841 : ℚ)) (y₂ := (24360 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1312) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1025) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (800) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (18081) 400 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (6592841) 135424 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (17697609) 160801 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_65` has rank at least 2: `P₁ = (-25, 300)`, `P₂ = (-16, 252)`. -/
theorem two_le_rank_E65 : 2 ≤ Module.rank ℤ (E (65 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 65) (x₁ := (-25 : ℚ)) (y₁ := (300 : ℚ)) (x₂ := (-16 : ℚ)) (y₂ := (252 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (104) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (585) 4 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (3185) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5265) 49 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (40) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7865) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_136` has rank at least 2: `P₁ = (-8, 384)`, `P₂ = (-64, 960)`. -/
theorem two_le_rank_E136 : 2 ≤ Module.rank ℤ (E (136 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 136) (x₁ := (-8 : ℚ)) (y₁ := (384 : ℚ)) (x₂ := (-64 : ℚ)) (y₂ := (960 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2312) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (153) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (153) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3400) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (8712) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (16337) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_137` has rank at least 2: `P₁ = (-3136/25, 77112/125)`, `P₂ = (-38025/289, 2151240/4913)`. -/
theorem two_le_rank_E137 : 2 ≤ Module.rank ℤ (E (137 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 137) (x₁ := (-3136 / 25 : ℚ)) (y₁ := (77112 / 125 : ℚ)) (x₂ := (-38025 / 289 : ℚ)) (y₂ := (2151240 / 4913 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (39593) 3136 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (898857) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (214816) 38025 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5316833) 784 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (2146592) 2209 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (188502273) 1073296 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_138` has rank at least 2: `P₁ = (150, 720)`, `P₂ = (162, 1080)`. -/
theorem two_le_rank_E138 : 2 ≤ Module.rank ℤ (E (138 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 138) (x₁ := (150 : ℚ)) (y₁ := (720 : ℚ)) (x₂ := (162 : ℚ)) (y₂ := (1080 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (150) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3312) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (162) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1725) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (588) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5566) 25 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_145` has rank at least 2: `P₁ = (-100, 1050)`, `P₂ = (-144, 204)`. -/
theorem two_le_rank_E145 : 2 ≤ Module.rank ℤ (E (145 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 145) (x₁ := (-100 : ℚ)) (y₁ := (1050 : ℚ)) (x₂ := (-144 : ℚ)) (y₂ := (204 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (261) 4 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7105) 9 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (145) 144 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (41905) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (226845) 484 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (10648945) 45369 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_154` has rank at least 2: `P₁ = (-98, 1176)`, `P₂ = (350, 5880)`. -/
theorem two_le_rank_E154 : 2 ≤ Module.rank ℤ (E (154 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 154) (x₁ := (-98 : ℚ)) (y₁ := (1176 : ℚ)) (x₂ := (350 : ℚ)) (y₂ := (5880 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (242) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (693) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (350) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (396) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (13552) 81 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3718) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_161` has rank at least 2: `P₁ = (-63, 1176)`, `P₂ = (289, 4080)`. -/
theorem two_le_rank_E161 : 2 ≤ Module.rank ℤ (E (161 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 161) (x₁ := (-63 : ℚ)) (y₁ := (1176 : ℚ)) (x₂ := (289 : ℚ)) (y₂ := (4080 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3703) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (368) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (128) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (36225) 64 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (59248) 361 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (16767) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_164` has rank at least 2: `P₁ = (-36, 960)`, `P₂ = (3364, 194880)`. -/
theorem two_le_rank_E164 : 2 ≤ Module.rank ℤ (E (164 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 164) (x₁ := (-36 : ℚ)) (y₁ := (960 : ℚ)) (x₂ := (3364 : ℚ)) (y₂ := (194880 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (5248) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1025) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (3200) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (18081) 100 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (6592841) 33856 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (70790436) 160801 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_194` has rank at least 2: `P₁ = (-144, 1560)`, `P₂ = (10658/49, 497568/343)`. -/
theorem two_le_rank_E194 : 2 ≤ Module.rank ℤ (E (194 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 194) (x₁ := (-144 : ℚ)) (y₁ := (1560 : ℚ)) (x₂ := (10658 / 49 : ℚ)) (y₂ := (497568 / 343 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2425) 36 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (32786) 25 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (10658) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (488977) 144 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5438402) 10609 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1874137) 4356 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_210` has rank at least 2: `P₁ = (-84, 1764)`, `P₂ = (-35, 1225)`. -/
theorem two_le_rank_E210 : 2 ≤ Module.rank ℤ (E (210 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 210) (x₁ := (-84 : ℚ)) (y₁ := (1764 : ℚ)) (x₂ := (-35 : ℚ)) (y₂ := (1225 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (525) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (490) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1260) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (294) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (240) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3150) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_219` has rank at least 2: `P₁ = (-144, 1980)`, `P₂ = (507, 10296)`. -/
theorem two_le_rank_E219 : 2 ≤ Module.rank ℤ (E (219 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 219) (x₁ := (-144 : ℚ)) (y₁ := (1980 : ℚ)) (x₂ := (507 : ℚ)) (y₂ := (10296 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1825) 16 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (26499) 25 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (507) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8833) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (15363507) 64009 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4896913) 1024 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_226` has rank at least 2: `P₁ = (-98, 2016)`, `P₂ = (6498, 523488)`. -/
theorem two_le_rank_E226 : 2 ≤ Module.rank ℤ (E (226 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 226) (x₁ := (-98 : ℚ)) (y₁ := (2016 : ℚ)) (x₂ := (6498 : ℚ)) (y₂ := (523488 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (25538) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9153) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (6498) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (189953) 784 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1245825) 10816 (by norm_num [Tr]) (by norm_num) 17 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12269314) 11025 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩

/-- `E_257` has rank at least 2: `P₁ = (34225/49, 5887440/343)`, `P₂ = (-114383025/485809, 535260279840/338608873)`. -/
theorem two_le_rank_E257 : 2 ≤ Module.rank ℤ (E (257 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 257) (x₁ := (34225 / 49 : ℚ)) (y₁ := (5887440 / 343 : ℚ)) (x₂ := (-114383025 / 485809 : ℚ)) (y₂ := (535260279840 / 338608873 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (21632) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6016113) 10816 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2690761216) 114383025 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (30741818033) 5234944 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (13925370497) 138109504 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (84913655553) 54184321 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_260` has rank at least 2: `P₁ = (-100, 2400)`, `P₂ = (-64, 2016)`. -/
theorem two_le_rank_E260 : 2 ≤ Module.rank ℤ (E (260 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 260) (x₁ := (-100 : ℚ)) (y₁ := (2400 : ℚ)) (x₂ := (-64 : ℚ)) (y₂ := (2016 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (416) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (585) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (3185) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (21060) 49 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (160) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7865) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_265` has rank at least 2: `P₁ = (-225, 2100)`, `P₂ = (7225/9, 579700/27)`. -/
theorem two_le_rank_E265 : 2 ≤ Module.rank ℤ (E (265 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 265) (x₁ := (-225 : ℚ)) (y₁ := (2100 : ℚ)) (x₂ := (7225 / 9 : ℚ)) (y₂ := (579700 / 27 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (424) 9 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12985) 4 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (4840) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (254665) 484 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (15391465) 304704 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (176884585) 58081 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_291` has rank at least 2: `P₁ = (-3, 504)`, `P₂ = (2883, 154008)`. -/
theorem two_le_rank_E291 : 2 ≤ Module.rank ℤ (E (291 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 291) (x₁ := (-3 : ℚ)) (y₁ := (504 : ℚ)) (x₂ := (2883 : ℚ)) (y₂ := (154008 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (28227) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4753) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2883) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (51313) 144 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (10627417) 7744 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (45403275) 109561 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩

/-- `E_299` has rank at least 2: `P₁ = (637, 14196)`, `P₂ = (28561/36, 4470895/216)`. -/
theorem two_le_rank_E299 : 2 ≤ Module.rank ℤ (E (299 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 299) (x₁ := (637 : ℚ)) (y₁ := (14196 : ℚ)) (x₂ := (28561 / 36 : ℚ)) (y₂ := (4470895 / 216 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (637) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (828) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (17797) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (904475) 1369 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (56081077) 187489 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1289613312) 841 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_306` has rank at least 2: `P₁ = (-18, 1296)`, `P₂ = (-144, 3240)`. -/
theorem two_le_rank_E306 : 2 ≤ Module.rank ℤ (E (306 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 306) (x₁ := (-18 : ℚ)) (y₁ := (1296 : ℚ)) (x₂ := (-144 : ℚ)) (y₂ := (3240 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5202) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1377) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1377) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (850) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (19602) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (147033) 64 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_313` has rank at least 2: `P₁ = (-25, 1560)`, `P₂ = (-2379003746601024/8394028590025, 54383812638162794191224/24319557362306981125)`. -/
theorem two_le_rank_E313 : 2 ≤ Module.rank ℤ (E (313 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 313) (x₁ := (-25 : ℚ)) (y₁ := (1560 : ℚ)) (x₂ := (-2379003746601024 / 8394028590025 : ℚ)) (y₂ := (54383812638162794191224 / 24319557362306981125 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (90144) 25 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (52897) 144 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (77726414250038713) 2379003746601024 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1566982759622279737) 248327202076801 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1020803795979552) 450940556800321 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (44337951203241447937) 510401897989776 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_323` has rank at least 2: `P₁ = (7225/16, 429165/64)`, `P₂ = (8993/16, 697935/64)`. -/
theorem two_le_rank_E323 : 2 ≤ Module.rank ℤ (E (323 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 323) (x₁ := (7225 / 16 : ℚ)) (y₁ := (429165 / 64 : ℚ)) (x₂ := (8993 / 16 : ℚ)) (y₂ := (697935 / 64 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (2057) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (235467) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (8993) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (269059) 225 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (18635553) 43264 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (36446275) 16129 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_330` has rank at least 2: `P₁ = (-30, 1800)`, `P₂ = (-150, 3600)`. -/
theorem two_le_rank_E330 : 2 ≤ Module.rank ℤ (E (330 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 330) (x₁ := (-30 : ℚ)) (y₁ := (1800 : ℚ)) (x₂ := (-150 : ℚ)) (y₂ := (3600 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3630) 1 (by norm_num [Tr]) (by norm_num) 23 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (396) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (726) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (880) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (405) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3234) 1 (by norm_num [Tr]) (by norm_num) 23 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_353` has rank at least 2: `P₁ = (-225, 4080)`, `P₂ = (-8590385836096/69984057025, 67888429389083699208/18513932365678625)`. -/
theorem two_le_rank_E353 : 2 ≤ Module.rank ℤ (E (353 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 353) (x₁ := (-225 : ℚ)) (y₁ := (4080 : ℚ)) (x₂ := (-8590385836096 / 69984057025 : ℚ)) (y₂ := (67888429389083699208 / 18513932365678625 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (45184) 225 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (102017) 64 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (5688237161686337) 8590385836096 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11753049561970113) 16113986293729 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1833875015025152) 165650516739841 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (20965224180586786497) 916937507512576 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_369` has rank at least 2: `P₁ = (-81, 3240)`, `P₂ = (7569, 657720)`. -/
theorem two_le_rank_E369 : 2 ≤ Module.rank ℤ (E (369 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 369) (x₁ := (-81 : ℚ)) (y₁ := (3240 : ℚ)) (x₂ := (7569 : ℚ)) (y₂ := (657720 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1312) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9225) 16 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (7200) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (162729) 400 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (59335569) 135424 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (159278481) 160801 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_371` has rank at least 2: `P₁ = (-196, 4410)`, `P₂ = (3388/9, 33418/27)`. -/
theorem two_le_rank_E371 : 2 ≤ Module.rank ℤ (E (371 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 371) (x₁ := (-196 : ℚ)) (y₁ := (4410 : ℚ)) (x₂ := (3388 / 9 : ℚ)) (y₂ := (33418 / 27 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1325) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (30051) 25 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3388) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (50933) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1258432) 1369 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (252333) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_386` has rank at least 2: `P₁ = (-98, 3696)`, `P₂ = (-1245456/5329, 1826992440/389017)`. -/
theorem two_le_rank_E386 : 2 ≤ Module.rank ℤ (E (386 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 386) (x₁ := (-98 : ℚ)) (y₁ := (3696 : ℚ)) (x₂ := (-1245456 / 5329 : ℚ)) (y₂ := (1826992440 / 389017 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (74498) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (23353) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (78313417) 311364 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (637372850) 405769 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (6372979202) 16507969 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (614948915137) 112896 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_395` has rank at least 2: `P₁ = (405, 1800)`, `P₂ = (198025/484, 22968675/10648)`. -/
theorem two_le_rank_E395 : 2 ≤ Module.rank ℤ (E (395 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 395) (x₁ := (405 : ℚ)) (y₁ := (1800 : ℚ)) (x₂ := (198025 / 484 : ℚ)) (y₂ := (22968675 / 10648 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (405) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (31600) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (6845) 484 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (30747195) 1369 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1063902845) 160801 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8906611996) 20007729 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_410` has rank at least 2: `P₁ = (-400, 1800)`, `P₂ = (1210, 39600)`. -/
theorem two_le_rank_E410 : 2 ≤ Module.rank ℤ (E (410 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 410) (x₁ := (-400 : ℚ)) (y₁ := (1800 : ℚ)) (x₂ := (1210 : ℚ)) (y₂ := (39600 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (41) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (33210) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1210) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3321) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8892490) 13689 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (725249) 400 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_426` has rank at least 2: `P₁ = (726, 15840)`, `P₂ = (588, 9828)`. -/
theorem two_le_rank_E426 : 2 ≤ Module.rank ℤ (E (426 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 426) (x₁ := (726 : ℚ)) (y₁ := (15840 : ℚ)) (x₂ := (588 : ℚ)) (y₂ := (9828 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (726) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (40896) 25 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (588) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (23998) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (308898) 529 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9482973) 3481 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_434` has rank at least 2: `P₁ = (448, 2352)`, `P₂ = (1134, 35280)`. -/
theorem two_le_rank_E434 : 2 ≤ Module.rank ℤ (E (434 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 434) (x₁ := (448 : ℚ)) (y₁ := (2352 : ℚ)) (x₂ := (1134 : ℚ)) (y₂ := (35280 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (448) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (27342) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1134) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (24304) 25 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (722) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (62713) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_442` has rank at least 2: `P₁ = (5850, 446160)`, `P₂ = (7225/16, 125715/64)`. -/
theorem two_le_rank_E442 : 2 ≤ Module.rank ℤ (E (442 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 442) (x₁ := (5850 : ℚ)) (y₁ := (446160 : ℚ)) (x₂ := (7225 / 16 : ℚ)) (y₂ := (125715 / 64 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5850) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2057) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (153) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (371722) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5596194266) 11937025 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (209083833) 13924 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_457` has rank at least 2: `P₁ = (105625/49, 33547800/343)`, `P₂ = (-1016064/235225, 108352967184/114084125)`. -/
theorem two_le_rank_E457 : 2 ≤ Module.rank ℤ (E (457 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 457) (x₁ := (105625 / 49 : ℚ)) (y₁ := (33547800 / 343 : ℚ)) (x₂ := (-1016064 / 235225 : ℚ)) (y₂ := (108352967184 / 114084125 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (83232) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (29252113) 41616 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (48662164777) 1016064 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (49590847273) 106481761 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (123974043499296) 120329203225 (by norm_num [Tr]) (by norm_num) 19 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (116977467623473) 135638997264 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_465` has rank at least 2: `P₁ = (-15, 1800)`, `P₂ = (-1815/4, 17325/8)`. -/
theorem two_le_rank_E465 : 2 ≤ Module.rank ℤ (E (465 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 465) (x₁ := (-15 : ℚ)) (y₁ := (1800 : ℚ)) (x₂ := (-1815 / 4 : ℚ)) (y₂ := (17325 / 8 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14415) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (496) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (57660) 121 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (37975) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (40) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (391065) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

end CongruentNumberCurves
