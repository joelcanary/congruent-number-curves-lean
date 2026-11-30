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

/-- `E_505` has rank at least 2: `P₁ = (-100, 4950)`, `P₂ = (-28224/169, 13531224/2197)`. -/
theorem two_le_rank_E505 : 2 ≤ Module.rank ℤ (E (505 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 505) (x₁ := (-100 : ℚ)) (y₁ := (4950 : ℚ)) (x₂ := (-28224 / 169 : ℚ)) (y₂ := (13531224 / 2197 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (8181) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (61105) 81 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (28846105) 28224 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (57352345) 57121 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (126405) 1444 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (160069345) 25281 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_514` has rank at least 2: `P₁ = (-64, 4080)`, `P₂ = (-1016738/5329, 2564609664/389017)`. -/
theorem two_le_rank_E514 : 2 ≤ Module.rank ℤ (E (514 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 514) (x₁ := (-64 : ℚ)) (y₁ := (4080 : ℚ)) (x₂ := (-1016738 / 5329 : ℚ)) (y₂ := (2564609664 / 389017 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (57825) 16 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (148546) 225 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (703950242) 508369 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (241312977) 215296 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5218537122) 8059921 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (601465871153) 134467216 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_544` has rank at least 2: `P₁ = (-32, 3072)`, `P₂ = (-256, 7680)`. -/
theorem two_le_rank_E544 : 2 ≤ Module.rank ℤ (E (544 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 544) (x₁ := (-32 : ℚ)) (y₁ := (3072 : ℚ)) (x₂ := (-256 : ℚ)) (y₂ := (7680 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9248) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (612) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (612) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (13600) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (34848) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (16337) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_546` has rank at least 2: `P₁ = (-42, 3528)`, `P₂ = (-507, 4563)`. -/
theorem two_le_rank_E546 : 2 ≤ Module.rank ℤ (E (546 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 546) (x₁ := (-42 : ℚ)) (y₁ := (3528 : ℚ)) (x₂ := (-507 : ℚ)) (y₂ := (4563 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7098) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (637) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (588) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14742) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (532350) 961 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (75504) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_548` has rank at least 2: `P₁ = (-12544/25, 616896/125)`, `P₂ = (-152100/289, 17209920/4913)`. -/
theorem two_le_rank_E548 : 2 ≤ Module.rank ℤ (E (548 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 548) (x₁ := (-12544 / 25 : ℚ)) (y₁ := (616896 / 125 : ℚ)) (x₂ := (-152100 / 289 : ℚ)) (y₂ := (17209920 / 4913 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (39593) 784 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3595428) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (859264) 38025 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5316833) 196 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (8586368) 2209 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (188502273) 268324 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_552` has rank at least 2: `P₁ = (-23, 2645)`, `P₂ = (648, 8640)`. -/
theorem two_le_rank_E552 : 2 ≤ Module.rank ℤ (E (552 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 552) (x₁ := (-23 : ℚ)) (y₁ := (2645 : ℚ)) (x₂ := (648 : ℚ)) (y₂ := (8640 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (13248) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (600) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (648) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6900) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (684664) 1225 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (88752) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_561` has rank at least 2: `P₁ = (-17, 2312)`, `P₂ = (-272, 8092)`. -/
theorem two_le_rank_E561 : 2 ≤ Module.rank ℤ (E (561 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 561) (x₁ := (-17 : ℚ)) (y₁ := (2312 : ℚ)) (x₂ := (-272 : ℚ)) (y₂ := (8092 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (18513) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9537) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (18513) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1617) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (2176) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (202521) 64 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_580` has rank at least 2: `P₁ = (-400, 8400)`, `P₂ = (-576, 1632)`. -/
theorem two_le_rank_E580 : 2 ≤ Module.rank ℤ (E (580 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 580) (x₁ := (-400 : ℚ)) (y₁ := (8400 : ℚ)) (x₂ := (-576 : ℚ)) (y₂ := (1632 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (261) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (28420) 9 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (145) 36 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (167620) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (226845) 121 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (42595780) 45369 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_585` has rank at least 2: `P₁ = (-225, 8100)`, `P₂ = (-144, 6804)`. -/
theorem two_le_rank_E585 : 2 ≤ Module.rank ℤ (E (585 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 585) (x₁ := (-225 : ℚ)) (y₁ := (8100 : ℚ)) (x₂ := (-144 : ℚ)) (y₂ := (6804 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (936) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5265) 4 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (28665) 16 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (47385) 49 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (40) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (70785) 4 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_602` has rank at least 2: `P₁ = (-98, 5880)`, `P₂ = (-277207/484, 47243595/10648)`. -/
theorem two_le_rank_E602 : 2 ≤ Module.rank ℤ (E (602 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 602) (x₁ := (-98 : ℚ)) (y₁ := (5880 : ℚ)) (x₂ := (-277207 / 484 : ℚ)) (y₂ := (47243595 / 10648 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3698) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7525) 9 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (25057648) 39601 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6985350) 289 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2872926) 4225 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (16636012) 1681 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_609` has rank at least 2: `P₁ = (-441, 8820)`, `P₂ = (-567, 5292)`. -/
theorem two_le_rank_E609 : 2 ≤ Module.rank ℤ (E (609 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 609) (x₁ := (-441 : ℚ)) (y₁ := (8820 : ℚ)) (x₂ := (-567 : ℚ)) (y₂ := (5292 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (232) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (15225) 4 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5887) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (17052) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1792) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (208887) 169 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_616` has rank at least 2: `P₁ = (-392, 9408)`, `P₂ = (1400, 47040)`. -/
theorem two_le_rank_E616 : 2 ≤ Module.rank ℤ (E (616 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 616) (x₁ := (-392 : ℚ)) (y₁ := (9408 : ℚ)) (x₂ := (1400 : ℚ)) (y₂ := (47040 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (968) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2772) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1400) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1584) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (54208) 81 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14872) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_644` has rank at least 2: `P₁ = (-252, 9408)`, `P₂ = (1156, 32640)`. -/
theorem two_le_rank_E644 : 2 ≤ Module.rank ℤ (E (644 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 644) (x₁ := (-252 : ℚ)) (y₁ := (9408 : ℚ)) (x₂ := (1156 : ℚ)) (y₂ := (32640 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14812) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1472) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (512) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (36225) 16 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (236992) 361 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (67068) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_651` has rank at least 2: `P₁ = (-525, 8820)`, `P₂ = (-363, 10296)`. -/
theorem two_le_rank_E651 : 2 ≤ Module.rank ℤ (E (651 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 651) (x₁ := (-525 : ℚ)) (y₁ := (8820 : ℚ)) (x₂ := (-363 : ℚ)) (y₂ := (10296 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (20181) 25 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6076) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (141267) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (36673) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (78652) 81 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1745517) 529 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_656` has rank at least 2: `P₁ = (-144, 7680)`, `P₂ = (13456, 1559040)`. -/
theorem two_le_rank_E656 : 2 ≤ Module.rank ℤ (E (656 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 656) (x₁ := (-144 : ℚ)) (y₁ := (7680 : ℚ)) (x₂ := (13456 : ℚ)) (y₂ := (1559040 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (20992) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1025) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (12800) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (18081) 25 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (6592841) 8464 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (283161744) 160801 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_658` has rank at least 2: `P₁ = (1792, 70560)`, `P₂ = (1458, 49680)`. -/
theorem two_le_rank_E658 : 2 ≤ Module.rank ℤ (E (658 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 658) (x₁ := (1792 : ℚ)) (y₁ := (70560 : ℚ)) (x₂ := (1458 : ℚ)) (y₂ := (49680 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1792) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (115150) 81 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1458) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (174041) 100 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (18354350) 27889 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (862574832) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_674` has rank at least 2: `P₁ = (-576, 8400)`, `P₂ = (-1039682/1681, 459109728/68921)`. -/
theorem two_le_rank_E674 : 2 ≤ Module.rank ℤ (E (674 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 674) (x₁ := (-576 : ℚ)) (y₁ := (8400 : ℚ)) (x₂ := (-1039682 / 1681 : ℚ)) (y₂ := (459109728 / 68921 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (16513) 144 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (421250) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (381818978) 519841 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (183047953) 11664 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (14461442) 5041 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1504627153) 1382976 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_689` has rank at least 2: `P₁ = (-400, 11220)`, `P₂ = (-81796/289, 51921870/4913)`. -/
theorem two_le_rank_E689 : 2 ≤ Module.rank ℤ (E (689 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 689) (x₁ := (-400 : ℚ)) (y₁ := (11220 : ℚ)) (x₂ := (-81796 / 289 : ℚ)) (y₂ := (51921870 / 4913 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (199121) 400 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (750321) 289 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (478325) 484 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14888601) 9025 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (8125) 324 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (24093641) 625 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_721` has rank at least 2: `P₁ = (847, 12936)`, `P₂ = (5329, 385440)`. -/
theorem two_le_rank_E721 : 2 ≤ Module.rank ℤ (E (721 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 721) (x₁ := (847 : ℚ)) (y₁ := (12936 : ℚ)) (x₂ := (5329 : ℚ)) (y₂ := (385440 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (847) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (80752) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (4608) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2181025) 2304 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (59248) 81 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12117847) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_723` has rank at least 2: `P₁ = (-28227/49, 3596760/343)`, `P₂ = (-32400/169, 21206340/2197)`. -/
theorem two_le_rank_E723 : 2 ≤ Module.rank ℤ (E (723 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 723) (x₁ := (-28227 / 49 : ℚ)) (y₁ := (3596760 / 343 : ℚ)) (x₂ := (-32400 / 169 : ℚ)) (y₂ := (21206340 / 2197 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8537907) 9409 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2556769) 400 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (7212889) 3600 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (37255467) 29929 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (28774227) 37249 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2237494369) 102400 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_731` has rank at least 2: `P₁ = (25857/16, 3708159/64)`, `P₂ = (48841/64, 3099525/512)`. -/
theorem two_le_rank_E731 : 2 ≤ Module.rank ℤ (E (731 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 731) (x₁ := (25857 / 16 : ℚ)) (y₁ := (3708159 / 64 : ℚ)) (x₂ := (48841 / 64 : ℚ)) (y₂ := (3099525 / 512 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (25857) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (94987) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (2057) 64 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4111875) 121 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1289985857) 976144 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (86152526203) 33907329 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_761` has rank at least 2: `P₁ = (-1600/841, 25599960/24389)`, `P₂ = (3171961/2401, 4617848040/117649)`. -/
theorem two_le_rank_E761 : 2 ≤ Module.rank ℤ (E (761 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 761) (x₁ := (-1600 / 841 : ℚ)) (y₁ := (25599960 / 24389 : ℚ)) (x₂ := (3171961 / 2401 : ℚ)) (y₂ := (4617848040 / 117649 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (485823161) 1600 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (488258361) 638401 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1344800) 2401 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1902165921) 672400 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (550364292555239200) 1274077270019961 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1244754948762809921) 361605974083600 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_776` has rank at least 2: `P₁ = (-576, 12480)`, `P₂ = (42632/49, 3980544/343)`. -/
theorem two_le_rank_E776 : 2 ≤ Module.rank ℤ (E (776 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 776) (x₁ := (-576 : ℚ)) (y₁ := (12480 : ℚ)) (x₂ := (42632 / 49 : ℚ)) (y₂ := (3980544 / 343 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2425) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (131144) 25 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (42632) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (488977) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (21753608) 10609 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1874137) 1089 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_777` has rank at least 2: `P₁ = (-567/4, 72765/8)`, `P₂ = (-15876/25, 1410318/125)`. -/
theorem two_le_rank_E777 : 2 ≤ Module.rank ℤ (E (777 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 777) (x₁ := (-567 / 4 : ℚ)) (y₁ := (72765 / 8 : ℚ)) (x₂ := (-15876 / 25 : ℚ)) (y₂ := (1410318 / 125 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (38332) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (135975) 121 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (6253) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1306137) 169 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (7168) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1571871) 25 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_793` has rank at least 2: `P₁ = (-17424/25, 1248324/125)`, `P₂ = (-152100/841, 253241430/24389)`. -/
theorem two_le_rank_E793 : 2 ≤ Module.rank ℤ (E (793 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 793) (x₁ := (-17424 / 25 : ℚ)) (y₁ := (1248324 / 125 : ℚ)) (x₂ := (-152100 / 841 : ℚ)) (y₂ := (253241430 / 24389 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1903993) 17424 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (29538457) 2401 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2415661) 900 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (49959793) 39601 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (3448688272237) 40379294916 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4116905250549793) 265283713249 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_840` has rank at least 2: `P₁ = (-336, 14112)`, `P₂ = (-140, 9800)`. -/
theorem two_le_rank_E840 : 2 ≤ Module.rank ℤ (E (840 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 840) (x₁ := (-336 : ℚ)) (y₁ := (14112 : ℚ)) (x₂ := (-140 : ℚ)) (y₂ := (9800 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2100) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1960) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5040) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1176) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (960) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12600) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_850` has rank at least 2: `P₁ = (-50, 6000)`, `P₂ = (-306, 13872)`. -/
theorem two_le_rank_E850 : 2 ≤ Module.rank ℤ (E (850 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 850) (x₁ := (-50 : ℚ)) (y₁ := (6000 : ℚ)) (x₂ := (-306 : ℚ)) (y₂ := (13872 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14450) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3825) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (21250) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (3825) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide)))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (20825) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4050) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_866` has rank at least 2: `P₁ = (-578, 15504)`, `P₂ = (16600322/5329, 64969361856/389017)`. -/
theorem two_le_rank_E866 : 2 ≤ Module.rank ℤ (E (866 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 866) (x₁ := (-578 : ℚ)) (y₁ := (15504 : ℚ)) (x₂ := (16600322 / 5329 : ℚ)) (y₂ := (64969361856 / 389017 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (374978) 289 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (156313) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (16600322) 5329 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2296549297) 1498176 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (176908804777) 14699622564 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (51273310171250) 408565369 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_876` has rank at least 2: `P₁ = (-576, 15840)`, `P₂ = (2028, 82368)`. -/
theorem two_le_rank_E876 : 2 ≤ Module.rank ℤ (E (876 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 876) (x₁ := (-576 : ℚ)) (y₁ := (15840 : ℚ)) (x₂ := (2028 : ℚ)) (y₂ := (82368 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1825) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (105996) 25 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2028) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8833) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (61454028) 64009 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4896913) 256 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_889` has rank at least 2: `P₁ = (-7, 2352)`, `P₂ = (436921/289, 233597400/4913)`. -/
theorem two_le_rank_E889 : 2 ≤ Module.rank ℤ (E (889 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 889) (x₁ := (-7 : ℚ)) (y₁ := (2352 : ℚ)) (x₂ := (436921 / 289 : ℚ)) (y₂ := (233597400 / 4913 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (112903) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8128) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (180000) 289 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (308412769) 90000 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (183825954928) 144072009 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (44557995847) 8958049 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_890` has rank at least 2: `P₁ = (-90, 8400)`, `P₂ = (13690, 1598400)`. -/
theorem two_le_rank_E890 : 2 ≤ Module.rank ℤ (E (890 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 890) (x₁ := (-90 : ℚ)) (y₁ := (8400 : ℚ)) (x₂ := (13690 : ℚ)) (y₂ := (1598400 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (79210) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4361) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (13690) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (64881) 64 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (907889) 484 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (17694090) 10201 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩

/-- `E_904` has rank at least 2: `P₁ = (-392, 16128)`, `P₂ = (25992, 4187904)`. -/
theorem two_le_rank_E904 : 2 ≤ Module.rank ℤ (E (904 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 904) (x₁ := (-392 : ℚ)) (y₁ := (16128 : ℚ)) (x₂ := (25992 : ℚ)) (y₂ := (4187904 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (102152) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9153) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (25992) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (189953) 196 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1245825) 2704 (by norm_num [Tr]) (by norm_num) 17 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (49077256) 11025 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩

/-- `E_905` has rank at least 2: `P₁ = (-900, 2850)`, `P₂ = (-906304/2809, 2261098056/148877)`. -/
theorem two_le_rank_E905 : 2 ≤ Module.rank ℤ (E (905 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 905) (x₁ := (-900 : ℚ)) (y₁ := (2850 : ℚ)) (x₂ := (-906304 / 2809 : ℚ)) (y₂ := (2261098056 / 148877 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (181) 36 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (326705) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1480436105) 906304 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3120846345) 1635841 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (302877733205) 391169284 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (182971838841345) 60575546641 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_915` has rank at least 2: `P₁ = (-900, 4950)`, `P₂ = (960, 9000)`. -/
theorem two_le_rank_E915 : 2 ≤ Module.rank ℤ (E (915 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 915) (x₁ := (-900 : ℚ)) (y₁ := (4950 : ℚ)) (x₂ := (960 : ℚ)) (y₂ := (9000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (61) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (110715) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (960) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (38125) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (214552860) 14161 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (75836725) 73441 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_985` has rank at least 2: `P₁ = (-99225/169, 42102900/2197)`, `P₂ = (-166464/169, 235416/2197)`. -/
theorem two_le_rank_E985 : 2 ≤ Module.rank ℤ (E (985 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 985) (x₁ := (-99225 / 169 : ℚ)) (y₁ := (42102900 / 2197 : ℚ)) (x₂ := (-166464 / 169 : ℚ)) (y₂ := (235416 / 2197 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (2649256) 3969 (by norm_num [Tr]) (by norm_num) 17 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (26170465) 6724 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (985) 166464 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (327935065) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (4382440) 1521 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (726812785) 438244 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_987` has rank at least 2: `P₁ = (13125, 1499400)`, `P₂ = (3388, 188650)`. -/
theorem two_le_rank_E987 : 2 ≤ Module.rank ℤ (E (987 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 987) (x₁ := (13125 : ℚ)) (y₁ := (1499400 : ℚ)) (x₂ := (3388 : ℚ)) (y₂ := (188650 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (13125) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (331632) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3388) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (88125) 49 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (271803) 169 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (10307241) 2500 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_995` has rank at least 2: `P₁ = (2205, 92400)`, `P₂ = (198025/4, 88103325/8)`. -/
theorem two_le_rank_E995 : 2 ≤ Module.rank ℤ (E (995 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 995) (x₁ := (2205 : ℚ)) (y₁ := (92400 : ℚ)) (x₂ := (198025 / 4 : ℚ)) (y₂ := (88103325 / 8 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (2205) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (318400) 121 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (194045) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (40198995) 38809 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (364914245) 229441 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11804839996) 2732409 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

end CongruentNumberCurves
