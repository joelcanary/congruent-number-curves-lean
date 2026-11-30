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

/-- `E_1003` has rank at least 2: `P₁ = (67473/16, 17023545/64)`, `P₂ = (4515625/1024, 9344200875/32768)`. -/
theorem two_le_rank_E1003 : 2 ≤ Module.rank ℤ (E (1003 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1003) (x₁ := (67473 / 16 : ℚ)) (y₁ := (17023545 / 64 : ℚ)) (x₂ := (4515625 / 1024 : ℚ)) (y₂ := (9344200875 / 32768 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (67473) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4927739) 3025 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (3488553) 1024 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (327019123) 205209 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1236065393) 976144 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7687831275) 889249 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1025` has rank at least 2: `P₁ = (-225, 15000)`, `P₂ = (21025, 3045000)`. -/
theorem two_le_rank_E1025 : 2 ≤ Module.rank ℤ (E (1025 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1025) (x₁ := (-225 : ℚ)) (y₁ := (15000 : ℚ)) (x₂ := (21025 : ℚ)) (y₂ := (3045000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (32800) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (25625) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (20000) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (18081) 16 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (164821025) 135424 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (442440225) 160801 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_1028` has rank at least 2: `P₁ = (136900/49, 47099520/343)`, `P₂ = (-457532100/485809, 4282082238720/338608873)`. -/
theorem two_le_rank_E1028 : 2 ≤ Module.rank ℤ (E (1028 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1028) (x₁ := (136900 / 49 : ℚ)) (y₁ := (47099520 / 343 : ℚ)) (x₂ := (-457532100 / 485809 : ℚ)) (y₂ := (4282082238720 / 338608873 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (86528) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6016113) 2704 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (10763044864) 114383025 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (30741818033) 1308736 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (13925370497) 34527376 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (339654622212) 54184321 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_1040` has rank at least 2: `P₁ = (-400, 19200)`, `P₂ = (-256, 16128)`. -/
theorem two_le_rank_E1040 : 2 ≤ Module.rank ℤ (E (1040 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1040) (x₁ := (-400 : ℚ)) (y₁ := (19200 : ℚ)) (x₂ := (-256 : ℚ)) (y₂ := (16128 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1664) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2340) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (3185) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (84240) 49 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (640) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (31460) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1057` has rank at least 2: `P₁ = (70225/49, 12567360/343)`, `P₂ = (-776223/1936, 1668168495/85184)`. -/
theorem two_le_rank_E1057 : 2 ≤ Module.rank ℤ (E (1057 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1057) (x₁ := (70225 / 49 : ℚ)) (y₁ := (12567360 / 343 : ℚ)) (x₂ := (-776223 / 1936 : ℚ)) (y₂ := (1668168495 / 85184 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (18432) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (64486513) 9216 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (308999152) 110889 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (60886975) 25921 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14923772119706023) 12632813907289 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2019761172836464) 106155414225 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩

/-- `E_1060` has rank at least 2: `P₁ = (-900, 16800)`, `P₂ = (28900/9, 4637600/27)`. -/
theorem two_le_rank_E1060 : 2 ≤ Module.rank ℤ (E (1060 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1060) (x₁ := (-900 : ℚ)) (y₁ := (16800 : ℚ)) (x₂ := (28900 / 9 : ℚ)) (y₂ := (4637600 / 27 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1696) 9 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12985) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (19360) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (254665) 121 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (15391465) 76176 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (707538340) 58081 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_1073` has rank at least 2: `P₁ = (21025/9, 2708020/27)`, `P₂ = (2027610841/9025, 91300247263764/857375)`. -/
theorem two_le_rank_E1073 : 2 ≤ Module.rank ℤ (E (1073 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1073) (x₁ := (21025 / 9 : ℚ)) (y₁ := (2708020 / 27 : ℚ)) (x₂ := (2027610841 / 9025 : ℚ)) (y₂ := (91300247263764 / 857375 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (11368) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (567617) 196 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (2017927016) 9025 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (29540772657) 27269284 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (84233196973697) 93609073936 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (285118269640353) 78502513489 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1081` has rank at least 2: `P₁ = (1369, 31080)`, `P₂ = (-2783/144, 8210609/1728)`. -/
theorem two_le_rank_E1081 : 2 ≤ Module.rank ℤ (E (1081 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1081) (x₁ := (1369 : ℚ)) (y₁ := (31080 : ℚ)) (x₂ := (-2783 / 144 : ℚ)) (y₂ := (8210609 / 1728 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (288) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1324225) 144 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7316208) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (323783) 289 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2113042858007) 1790220721 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (88005901248) 3575881 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_1105` has rank at least 2: `P₁ = (-169, 14196)`, `P₂ = (-576, 22632)`. -/
theorem two_le_rank_E1105 : 2 ≤ Module.rank ℤ (E (1105 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1105) (x₁ := (-169 : ℚ)) (y₁ := (14196 : ℚ)) (x₂ := (-576 : ℚ)) (y₂ := (22632 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (6120) 1 (by norm_num [Tr]) (by norm_num) 19 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (54145) 36 (by norm_num [Tr]) (by norm_num) 19 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (584545) 576 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1857505) 529 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (8424) 121 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11722945) 324 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1113` has rank at least 2: `P₁ = (-63, 8820)`, `P₂ = (-11025/289, 33754140/4913)`. -/
theorem two_le_rank_E1113 : 2 ≤ Module.rank ℤ (E (1113 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1113) (x₁ := (-63 : ℚ)) (y₁ := (8820 : ℚ)) (x₂ := (-11025 / 289 : ℚ)) (y₂ := (33754140 / 4913 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (19663) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (31164) 25 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (783976) 25 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8816073) 7396 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2258368) 361 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (422965599) 265225 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1122` has rank at least 2: `P₁ = (-578, 23120)`, `P₂ = (-4352/9, 601120/27)`. -/
theorem two_le_rank_E1122 : 2 ≤ Module.rank ℤ (E (1122 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1122) (x₁ := (-578 : ℚ)) (y₁ := (23120 : ℚ)) (x₂ := (-4352 / 9 : ℚ)) (y₂ := (601120 / 27 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2178) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14025) 4 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (166617) 64 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (476850) 169 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (28594) 25 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (467313) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1131` has rank at least 2: `P₁ = (-117, 12168)`, `P₂ = (-61893/121, 30365244/1331)`. -/
theorem two_le_rank_E1131 : 2 ≤ Module.rank ℤ (E (1131 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1131) (x₁ := (-117 : ℚ)) (y₁ := (12168 : ℚ)) (x₂ := (-61893 / 121 : ℚ)) (y₂ := (30365244 / 1331 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (10933) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1392) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1322893) 529 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2881788) 961 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (8125) 36 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7791459) 625 (by norm_num [Tr]) (by norm_num) 19 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1145` has rank at least 2: `P₁ = (-2704/25, 1481844/125)`, `P₂ = (555025/484, 22808175/10648)`. -/
theorem two_le_rank_E1145 : 2 ≤ Module.rank ℤ (E (1145 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1145) (x₁ := (-2704 / 25 : ℚ)) (y₁ := (1481844 / 125 : ℚ)) (x₂ := (555025 / 484 : ℚ)) (y₂ := (22808175 / 10648 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (29679545) 2704 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (35871705) 25921 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (845) 484 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (254007945) 169 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (3743199421) 19236996 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (238979601305) 16345849 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_1146` has rank at least 2: `P₁ = (2028, 75348)`, `P₂ = (5202, 365976)`. -/
theorem two_le_rank_E1146 : 2 ≤ Module.rank ℤ (E (1146 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1146) (x₁ := (2028 : ℚ)) (y₁ := (75348 : ℚ)) (x₂ := (5202 : ℚ)) (y₂ := (365976 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2028) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (202078) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5202) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (303117) 169 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (610566) 529 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (116204400) 361 (by norm_num [Tr]) (by norm_num) 23 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1154` has rank at least 2: `P₁ = (-2, 1632)`, `P₂ = (590169418178/265787809, 387343293177225792/4333138650127)`. -/
theorem two_le_rank_E1154 : 2 ≤ Module.rank ℤ (E (1154 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1154) (x₁ := (-2 : ℚ)) (y₁ := (1632 : ℚ)) (x₂ := (590169418178 / 265787809 : ℚ)) (y₂ := (387343293177225792 / 4333138650127 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (665858) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (166753) 144 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (590169418178) 265787809 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (129376173303457) 35431285824 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2024983682406847825) 2337757698932496 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14841056903086097186) 3509503782334225 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_1155` has rank at least 2: `P₁ = (-420, 22050)`, `P₂ = (-605, 24200)`. -/
theorem two_le_rank_E1155 : 2 ≤ Module.rank ℤ (E (1155 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1155) (x₁ := (-420 : ℚ)) (y₁ := (22050 : ℚ)) (x₂ := (-605 : ℚ)) (y₂ := (24200 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12705) 4 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2475) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2205) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3696) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1588125) 1369 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (528220) 1 (by norm_num [Tr]) (by norm_num) 29 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1164` has rank at least 2: `P₁ = (-12, 4032)`, `P₂ = (11532, 1232064)`. -/
theorem two_le_rank_E1164 : 2 ≤ Module.rank ℤ (E (1164 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1164) (x₁ := (-12 : ℚ)) (y₁ := (4032 : ℚ)) (x₂ := (11532 : ℚ)) (y₂ := (1232064 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (112908) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4753) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (11532) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (51313) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (10627417) 1936 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (181613100) 109561 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩

/-- `E_1169` has rank at least 2: `P₁ = (12943, 1466472)`, `P₂ = (6080368/3249, 11708316172/185193)`. -/
theorem two_le_rank_E1169 : 2 ≤ Module.rank ℤ (E (1169 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1169) (x₁ := (12943 : ℚ)) (y₁ := (1466472 : ℚ)) (x₂ := (6080368 / 3249 : ℚ)) (y₂ := (11708316172 / 185193 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (12943) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1178352) 841 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (6080368) 3249 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1649700983) 326041 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (156291200) 1940449 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2743094132289) 78145600 (by norm_num [Tr]) (by norm_num) 19 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1178` has rank at least 2: `P₁ = (1900, 64980)`, `P₂ = (-6935599/10000, 25076325351/1000000)`. -/
theorem two_le_rank_E1178 : 2 ≤ Module.rank ℤ (E (1178 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1178) (x₁ := (1900 : ℚ)) (y₁ := (64980 : ℚ)) (x₂ := (-6935599 / 10000 : ℚ)) (y₂ := (25076325351 / 1000000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1900) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5022) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (447640000) 223729 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (22941702) 5041 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (560164869469) 391446225 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (65889582098) 5424241 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_1185` has rank at least 2: `P₁ = (-735, 25200)`, `P₂ = (-4335/4, 126225/8)`. -/
theorem two_le_rank_E1185 : 2 ≤ Module.rank ℤ (E (1185 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1185) (x₁ := (-735 : ℚ)) (y₁ := (25200 : ℚ)) (x₂ := (-4335 / 4 : ℚ)) (y₂ := (126225 / 8 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (93615) 49 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5056) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (374460) 289 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (238975) 9 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1310440) 961 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (425179185) 131044 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1186` has rank at least 2: `P₁ = (206082/49, 89756736/343)`, `P₂ = (-15555136/37249, 163077261360/7189057)`. -/
theorem two_le_rank_E1186 : 2 ≤ Module.rank ℤ (E (1186 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1186) (x₁ := (206082 / 49 : ℚ)) (y₁ := (89756736 / 343 : ℚ)) (x₂ := (-15555136 / 37249 : ℚ)) (y₂ := (163077261360 / 7189057 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (206082) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (39167057) 18496 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (8486475777) 3888784 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (35421342850) 14311089 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (111106849951778) 88147828609 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (53912543670513) 1383542416 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_1195` has rank at least 2: `P₁ = (3645, 207900)`, `P₂ = (696318005/73441, 18227800998000/19902511)`. -/
theorem two_le_rank_E1195 : 2 ≤ Module.rank ℤ (E (1195 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1195) (x₁ := (3645 : ℚ)) (y₁ := (207900 : ℚ)) (x₂ := (696318005 / 73441 : ℚ)) (y₂ := (18227800998000 / 19902511 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3645) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (115676) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (696318005) 73441 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (93697560000) 60855601 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (4129196425245) 10514861764 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6993072133847995) 825839285049 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1196` has rank at least 2: `P₁ = (2548, 113568)`, `P₂ = (28561/9, 4470895/27)`. -/
theorem two_le_rank_E1196 : 2 ≤ Module.rank ℤ (E (1196 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1196) (x₁ := (2548 : ℚ)) (y₁ := (113568 : ℚ)) (x₂ := (28561 / 9 : ℚ)) (y₂ := (4470895 / 27 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2548) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3312) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (17797) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3617900) 1369 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (224324308) 187489 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5158453248) 841 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1201` has rank at least 2: `P₁ = (-49, 8400)`, `P₂ = (-6410905121424384/6819749446225, 408150362318740042973664/17809536987585969625)`. -/
theorem two_le_rank_E1201 : 2 ≤ Module.rank ℤ (E (1201 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1201) (x₁ := (-49 : ℚ)) (y₁ := (8400 : ℚ)) (x₂ := (-6410905121424384 / 6819749446225 : ℚ)) (y₂ := (408150362318740042973664 / 17809536987585969625 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1383552) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (750625) 576 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2137316370153701041) 6410905121424384 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (17536310471815071409) 1779613963491841 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (16005624974467200) 299178217839361 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (441146338386879699361) 8002812487233600 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1217` has rank at least 2: `P₁ = (-2262016/4225, 6944775648/274625)`, `P₂ = (-7509089025/6723649, 281726688174240/17434421857)`. -/
theorem two_le_rank_E1217 : 2 ≤ Module.rank ℤ (E (1217 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1217) (x₁ := (-2262016 / 4225 : ℚ)) (y₁ := (6944775648 / 274625 : ℚ)) (x₂ := (-7509089025 / 6723649 : ℚ)) (y₂ := (281726688174240 / 17434421857 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (3504727553) 2262016 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9010474497) 2879809 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (819761230336) 7509089025 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9548441958593) 336795904 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (5799275107232391291392) 8506755097442518849 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (16128120303266952900358593) 2899637553616195645696 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1224` has rank at least 2: `P₁ = (-72, 10368)`, `P₂ = (-576, 25920)`. -/
theorem two_le_rank_E1224 : 2 ≤ Module.rank ℤ (E (1224 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1224) (x₁ := (-72 : ℚ)) (y₁ := (10368 : ℚ)) (x₂ := (-576 : ℚ)) (y₂ := (25920 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (20808) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1377) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1377) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3400) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (78408) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (147033) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1233` has rank at least 2: `P₁ = (-28224/25, 2082024/125)`, `P₂ = (-342225/289, 58083480/4913)`. -/
theorem two_le_rank_E1233 : 2 ≤ Module.rank ℤ (E (1233 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1233) (x₁ := (-28224 / 25 : ℚ)) (y₁ := (2082024 / 125 : ℚ)) (x₂ := (-342225 / 289 : ℚ)) (y₂ := (58083480 / 4913 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (356337) 3136 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8089713) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (214816) 4225 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (47851497) 784 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (19319328) 2209 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1696520457) 1073296 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1241` has rank at least 2: `P₁ = (-441, 24360)`, `P₂ = (2809, 133560)`. -/
theorem two_le_rank_E1241 : 2 ≤ Module.rank ℤ (E (1241 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1241) (x₁ := (-441 : ℚ)) (y₁ := (24360 : ℚ)) (x₂ := (2809 : ℚ)) (y₂ := (133560 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (992800) 441 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1043681) 400 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1568) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2513025) 784 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (60809) 30976 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (76943241) 49 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩

/-- `E_1242` has rank at least 2: `P₁ = (1350, 19440)`, `P₂ = (-1058, 21160)`. -/
theorem two_le_rank_E1242 : 2 ≤ Module.rank ℤ (E (1242 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1242) (x₁ := (1350 : ℚ)) (y₁ := (19440 : ℚ)) (x₂ := (-1058 : ℚ)) (y₂ := (21160 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1350) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (29808) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1458) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (15525) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5292) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (50094) 25 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩

/-- `E_1249` has rank at least 2: `P₁ = (-101761/289, 110476080/4913)`, `P₂ = (7726038890656321/2144839333729, 636972589666349845140960/3141175114908131183)`. -/
theorem two_le_rank_E1249 : 2 ≤ Module.rank ℤ (E (1249 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1249) (x₁ := (-101761 / 289 : ℚ)) (y₁ := (110476080 / 4913 : ℚ)) (x₂ := (7726038890656321 / 2144839333729 : ℚ)) (y₂ := (636972589666349845140960 / 3141175114908131183 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (323740800) 101761 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (288969889) 129600 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (5047134562828800) 2144839333729 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6497887039943159329) 2523567281414400 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (54621573608702892769) 657683175503822400 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1697514146017251247969) 43732244682708481 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_1252` has rank at least 2: `P₁ = (-100, 12480)`, `P₂ = (-9516014986404096/8394028590025, 435070501105302353529792/24319557362306981125)`. -/
theorem two_le_rank_E1252 : 2 ≤ Module.rank ℤ (E (1252 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1252) (x₁ := (-100 : ℚ)) (y₁ := (12480 : ℚ)) (x₂ := (-9516014986404096 / 8394028590025 : ℚ)) (y₂ := (435070501105302353529792 / 24319557362306981125 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (360576) 25 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (52897) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (77726414250038713) 594750936650256 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6267931038489118948) 248327202076801 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (4083215183918208) 450940556800321 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (44337951203241447937) 127600474497444 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1254` has rank at least 2: `P₁ = (-198, 17424)`, `P₂ = (-528, 26136)`. -/
theorem two_le_rank_E1254 : 2 ≤ Module.rank ℤ (E (1254 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1254) (x₁ := (-198 : ℚ)) (y₁ := (17424 : ℚ)) (x₂ := (-528 : ℚ)) (y₂ := (26136 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7942) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6897) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11913) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3078) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (35574) 25 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (317889) 16 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1282` has rank at least 2: `P₁ = (-400, 24360)`, `P₂ = (2837576589282/2134532401, 1264584017908374240/98617531458601)`. -/
theorem two_le_rank_E1282 : 2 ≤ Module.rank ℤ (E (1282 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1282) (x₁ := (-400 : ℚ)) (y₁ := (24360 : ℚ)) (x₂ := (2837576589282 / 2134532401 : ℚ)) (y₂ := (1264584017908374240 / 98617531458601 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (282681) 100 (by norm_num [Tr]) (by norm_num) 17 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1078162) 441 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2837576589282) 2134532401 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (893241052160081) 12638256400 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (333773312943845378) 179701344204529 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (141037609053512889) 20163063508900 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩

/-- `E_1292` has rank at least 2: `P₁ = (7225/4, 429165/8)`, `P₂ = (8993/4, 697935/8)`. -/
theorem two_le_rank_E1292 : 2 ≤ Module.rank ℤ (E (1292 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1292) (x₁ := (7225 / 4 : ℚ)) (y₁ := (429165 / 8 : ℚ)) (x₂ := (8993 / 4 : ℚ)) (y₂ := (697935 / 8 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (2057) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (941868) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (8993) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1076236) 225 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (18635553) 10816 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (145785100) 16129 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1305` has rank at least 2: `P₁ = (-900, 28350)`, `P₂ = (-1296, 5508)`. -/
theorem two_le_rank_E1305 : 2 ≤ Module.rank ℤ (E (1305 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1305) (x₁ := (-900 : ℚ)) (y₁ := (28350 : ℚ)) (x₂ := (-1296 : ℚ)) (y₂ := (5508 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2349) 4 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7105) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (145) 16 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (377145) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (2041605) 484 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (10648945) 5041 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1320` has rank at least 2: `P₁ = (-120, 14400)`, `P₂ = (-495, 27225)`. -/
theorem two_le_rank_E1320 : 2 ≤ Module.rank ℤ (E (1320 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1320) (x₁ := (-120 : ℚ)) (y₁ := (14400 : ℚ)) (x₂ := (-495 : ℚ)) (y₂ := (27225 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14520) 1 (by norm_num [Tr]) (by norm_num) 23 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1584) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3520) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2904) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (44616) 25 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8820) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1321` has rank at least 2: `P₁ = (-8714304/7225, 11491259256/614125)`, `P₂ = (2151197161/519841, 94554453112680/374805361)`. -/
theorem two_le_rank_E1321 : 2 ≤ Module.rank ℤ (E (1321 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1321) (x₁ := (-8714304 / 7225 : ℚ)) (y₁ := (11491259256 / 614125 : ℚ)) (x₂ := (2151197161 / 519841 : ℚ)) (y₂ := (94554453112680 / 374805361 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1096325641) 8714304 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (24119516809) 829921 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1464487200) 519841 (by norm_num [Tr]) (by norm_num) 13 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1874437654081) 732243600 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (875520797472) 2266045609 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3431206648225) 331385616 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_1330` has rank at least 2: `P₁ = (-475, 27075)`, `P₂ = (19845, 2789325)`. -/
theorem two_le_rank_E1330 : 2 ≤ Module.rank ℤ (E (1330 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1330) (x₁ := (-475 : ℚ)) (y₁ := (27075 : ℚ)) (x₂ := (19845 : ℚ)) (y₂ := (2789325 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3724) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (25270) 9 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (19845) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (804650) 529 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (97280) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1137150) 169 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩

/-- `E_1339` has rank at least 2: `P₁ = (28717, 4861116)`, `P₂ = (142129/36, 50406785/216)`. -/
theorem two_le_rank_E1339 : 2 ≤ Module.rank ℤ (E (1339 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1339) (x₁ := (28717 : ℚ)) (y₁ := (4861116 : ℚ)) (x₂ := (142129 / 36 : ℚ)) (y₂ := (50406785 / 216 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (28717) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (119068) 81 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (93925) 36 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (19604299) 7225 (by norm_num [Tr]) (by norm_num) 23 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (826393477) 368449 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (67966954432) 12809241 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1346` has rank at least 2: `P₁ = (227138, 108249792)`, `P₂ = (-7056/289, 32670120/4913)`. -/
theorem two_le_rank_E1346 : 2 ≤ Module.rank ℤ (E (1346 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1346) (x₁ := (227138 : ℚ)) (y₁ := (108249792 : ℚ)) (x₂ := (-7056 / 289 : ℚ)) (y₂ := (32670120 / 4913 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (227138) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (38442433) 28224 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (128522137) 1764 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (266541650) 190969 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1413139385858) 47018449 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (369106554553) 250715556 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_1379` has rank at least 2: `P₁ = (-196, 19110)`, `P₂ = (10726865212/7634169, 213188912401654/21093208947)`. -/
theorem two_le_rank_E1379 : 2 ≤ Module.rank ℤ (E (1379 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1379) (x₁ := (-196 : ℚ)) (y₁ := (19110 : ℚ)) (x₂ := (10726865212 / 7634169 : ℚ)) (y₂ := (213188912401654 / 21093208947 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (33293) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (310275) 169 (by norm_num [Tr]) (by norm_num) 23 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (10726865212) 7634169 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (598159099973) 4068289 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1041310289102272) 644778486361 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (275779974542013) 15763053601 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_1386` has rank at least 2: `P₁ = (-308, 23716)`, `P₂ = (-539, 29645)`. -/
theorem two_le_rank_E1386 : 2 ≤ Module.rank ℤ (E (1386 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1386) (x₁ := (-308 : ℚ)) (y₁ := (23716 : ℚ)) (x₂ := (-539 : ℚ)) (y₂ := (29645 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6237) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2178) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3564) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3150) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (13552) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (33462) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1387` has rank at least 2: `P₁ = (-831744/625, 222786096/15625)`, `P₂ = (61218475/961, 478873488960/29791)`. -/
theorem two_le_rank_E1387 : 2 ≤ Module.rank ℤ (E (1387 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1387) (x₁ := (-831744 / 625 : ℚ)) (y₁ := (222786096 / 15625 : ℚ)) (x₂ := (61218475 / 961 : ℚ)) (y₂ := (478873488960 / 29791 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (134977) 2304 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (123999187) 1849 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (61218475) 961 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (120164497) 82944 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (40739669381032291) 29371684789225 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2144163057465457) 21678336 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_1393` has rank at least 2: `P₁ = (5286127/961, 11757465720/29791)`, `P₂ = (970225, 955670640)`. -/
theorem two_le_rank_E1393 : 2 ≤ Module.rank ℤ (E (1393 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1393) (x₁ := (5286127 / 961 : ℚ)) (y₁ := (11757465720 / 29791 : ℚ)) (x₂ := (970225 : ℚ)) (y₂ := (955670640 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5286127) 961 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (659167600) 281961 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (968832) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (676731937) 484416 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (316302998518254832) 66136856856849 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (81277896383849252311) 32024908130952025 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1411` has rank at least 2: `P₁ = (106097/16, 33767049/64)`, `P₂ = (395641/256, 101530035/4096)`. -/
theorem two_le_rank_E1411 : 2 ≤ Module.rank ℤ (E (1411 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1411) (x₁ := (106097 / 16 : ℚ)) (y₁ := (33767049 / 64 : ℚ)) (x₂ := (395641 / 256 : ℚ)) (y₂ := (101530035 / 4096 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (106097) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (628227) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (34425) 256 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (62819131) 2025 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (887942348433) 555262096 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (138727624768787) 6145148881 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1412` has rank at least 2: `P₁ = (-900, 32640)`, `P₂ = (-34361543344384/69984057025, 543107435112669593664/18513932365678625)`. -/
theorem two_le_rank_E1412 : 2 ≤ Module.rank ℤ (E (1412 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1412) (x₁ := (-900 : ℚ)) (y₁ := (32640 : ℚ)) (x₂ := (-34361543344384 / 69984057025 : ℚ)) (y₂ := (543107435112669593664 / 18513932365678625 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (180736) 225 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (102017) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (5688237161686337) 2147596459024 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (47012198247880452) 16113986293729 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (7335500060100608) 165650516739841 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (20965224180586786497) 229234376878144 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1419` has rank at least 2: `P₁ = (-363, 26136)`, `P₂ = (52371/25, 8816544/125)`. -/
theorem two_le_rank_E1419 : 2 ≤ Module.rank ℤ (E (1419 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1419) (x₁ := (-363 : ℚ)) (y₁ := (26136 : ℚ)) (x₂ := (52371 / 25 : ℚ)) (y₂ := (8816544 / 125 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5547) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (38313) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (52371) 25 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1888689) 256 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (22027137) 15376 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14615227) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_1434` has rank at least 2: `P₁ = (5766, 424080)`, `P₂ = (28812, 4884516)`. -/
theorem two_le_rank_E1434 : 2 ≤ Module.rank ℤ (E (1434 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1434) (x₁ := (5766 : ℚ)) (y₁ := (424080 : ℚ)) (x₂ := (28812 : ℚ)) (y₂ := (4884516 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5766) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (860400) 361 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (28812) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2409598) 1521 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (80365842) 27889 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7191430413) 1682209 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1443` has rank at least 2: `P₁ = (-507, 30420)`, `P₂ = (40605123/6889, 250870789260/571787)`. -/
theorem two_le_rank_E1443 : 2 ≤ Module.rank ℤ (E (1443 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1443) (x₁ := (-507 : ℚ)) (y₁ := (30420 : ℚ)) (x₂ := (40605123 / 6889 : ℚ)) (y₂ := (250870789260 / 571787 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4107) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12025) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (40605123) 6889 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (311700025) 131044 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (493587289) 3610000 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (32736141867) 1026169 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_1449` has rank at least 2: `P₁ = (-567, 31752)`, `P₂ = (2601, 110160)`. -/
theorem two_le_rank_E1449 : 2 ≤ Module.rank ℤ (E (1449 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1449) (x₁ := (-567 : ℚ)) (y₁ := (31752 : ℚ)) (x₂ := (2601 : ℚ)) (y₂ := (110160 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3703) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3312) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1152) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (326025) 64 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (533232) 361 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (150903) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_1476` has rank at least 2: `P₁ = (-324, 25920)`, `P₂ = (30276, 5261760)`. -/
theorem two_le_rank_E1476 : 2 ≤ Module.rank ℤ (E (1476 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1476) (x₁ := (-324 : ℚ)) (y₁ := (25920 : ℚ)) (x₂ := (30276 : ℚ)) (y₂ := (5261760 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (5248) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9225) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (28800) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (162729) 100 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (59335569) 33856 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (637113924) 160801 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_1482` has rank at least 2: `P₁ = (-468, 30420)`, `P₂ = (-507/49, 1635075/343)`. -/
theorem two_le_rank_E1482 : 2 ≤ Module.rank ℤ (E (1482 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1482) (x₁ := (-468 : ℚ)) (y₁ := (30420 : ℚ)) (x₂ := (-507 / 49 : ℚ)) (y₂ := (1635075 / 343 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4693) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2850) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (212268) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2778750) 1849 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (47878896) 13225 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (98622198) 27889 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_1484` has rank at least 2: `P₁ = (-784, 35280)`, `P₂ = (13552/9, 267344/27)`. -/
theorem two_le_rank_E1484 : 2 ≤ Module.rank ℤ (E (1484 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 1484) (x₁ := (-784 : ℚ)) (y₁ := (35280 : ℚ)) (x₂ := (13552 / 9 : ℚ)) (y₂ := (267344 / 27 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1325) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (120204) 25 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (13552) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (203732) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5033728) 1369 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1009332) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

end CongruentNumberCurves
