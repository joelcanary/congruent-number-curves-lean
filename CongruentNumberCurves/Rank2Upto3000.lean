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

/-- `E_2530` has rank at least 2: `P₁ = (-2420, 36300)`, `P₂ = (-414, 50784)`. -/
theorem two_le_rank_E2530 : 2 ≤ Module.rank ℤ (E (2530 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2530) (x₁ := (-2420 : ℚ)) (y₁ := (36300 : ℚ)) (x₂ := (-414 : ℚ)) (y₂ := (50784 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2645) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (113850) 1 (by norm_num [Tr]) (by norm_num) 19 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (139150) 9 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3520) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (10046630) 3481 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1885356) 49 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2569` has rank at least 2: `P₁ = (3703, 162288)`, `P₂ = (60333605641/15864289, 10927439660092920/63187463087)`. -/
theorem two_le_rank_E2569 : 2 ≤ Module.rank ℤ (E (2569 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2569) (x₁ := (3703 : ℚ)) (y₁ := (162288 : ℚ)) (x₂ := (60333605641 / 15864289 : ℚ)) (y₂ := (10927439660092920 / 63187463087 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3703) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1150912) 81 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (19578247200) 15864289 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (129848774363329) 9789123600 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (4631382470512) 1215847161 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2846046034553407) 215410159129 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2576` has rank at least 2: `P₁ = (-1008, 75264)`, `P₂ = (4624, 261120)`. -/
theorem two_le_rank_E2576 : 2 ≤ Module.rank ℤ (E (2576 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2576) (x₁ := (-1008 : ℚ)) (y₁ := (75264 : ℚ)) (x₂ := (4624 : ℚ)) (y₂ := (261120 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (59248) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5888) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (2048) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (36225) 4 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (947968) 361 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (268272) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2594` has rank at least 2: `P₁ = (-144, 31080)`, `P₂ = (-5014210082/5202961, 887296243658832/11867954041)`. -/
theorem two_le_rank_E2594 : 2 ≤ Module.rank ℤ (E (2594 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2594) (x₁ := (-144 : ℚ)) (y₁ := (31080 : ℚ)) (x₂ := (-5014210082 / 5202961 : ℚ)) (y₂ := (887296243658832 / 11867954041 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1588825) 36 (by norm_num [Tr]) (by norm_num) 11 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3551186) 1225 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (17504935641698) 2507105041 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6002091529513) 1060283844 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (111770865602) 28313041 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (60055929365233) 4790854656 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2604` has rank at least 2: `P₁ = (-279, 43245)`, `P₂ = (-1452, 82368)`. -/
theorem two_le_rank_E2604 : 2 ≤ Module.rank ℤ (E (2604 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2604) (x₁ := (-279 : ℚ)) (y₁ := (43245 : ℚ)) (x₂ := (-1452 : ℚ)) (y₂ := (82368 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (24304) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (80724) 25 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (565068) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (36673) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (821748) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (59248) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2605` has rank at least 2: `P₁ = (-1805, 79800)`, `P₂ = (-18605/9, 1945900/27)`. -/
theorem two_le_rank_E2605 : 2 ≤ Module.rank ℤ (E (2605 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2605) (x₁ := (-1805 : ℚ)) (y₁ := (79800 : ℚ)) (x₂ := (-18605 / 9 : ℚ)) (y₂ := (1945900 / 27 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1357205) 361 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (229761) 16 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12214845) 3721 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (10954025) 484 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (29743605) 13924 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (53291863045) 5948721 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2611` has rank at least 2: `P₁ = (-1764, 80850)`, `P₂ = (-668367/256, 6616617/4096)`. -/
theorem two_le_rank_E2611 : 2 ≤ Module.rank ℤ (E (2611 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2611) (x₁ := (-1764 : ℚ)) (y₁ := (80850 : ℚ)) (x₂ := (-668367 / 256 : ℚ)) (y₂ := (6616617 / 4096 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (45133) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1631875) 121 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (249319168) 95481 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (71231437) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1455958588) 110889 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (93009669013) 23804641 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2619` has rank at least 2: `P₁ = (-27, 13608)`, `P₂ = (25947, 4158216)`. -/
theorem two_le_rank_E2619 : 2 ≤ Module.rank ℤ (E (2619 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2619) (x₁ := (-27 : ℚ)) (y₁ := (13608 : ℚ)) (x₂ := (25947 : ℚ)) (y₂ := (4158216 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (254043) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (42777) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (25947) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (51313) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (95646753) 7744 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (408629475) 109561 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩

/-- `E_2624` has rank at least 2: `P₁ = (-576, 61440)`, `P₂ = (53824, 12472320)`. -/
theorem two_le_rank_E2624 : 2 ≤ Module.rank ℤ (E (2624 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2624) (x₁ := (-576 : ℚ)) (y₁ := (61440 : ℚ)) (x₂ := (53824 : ℚ)) (y₂ := (12472320 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (83968) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4100) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (51200) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (72324) 25 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (6592841) 2116 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1132646976) 160801 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_2632` has rank at least 2: `P₁ = (7168, 564480)`, `P₂ = (5832, 397440)`. -/
theorem two_le_rank_E2632 : 2 ≤ Module.rank ℤ (E (2632 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2632) (x₁ := (7168 : ℚ)) (y₁ := (564480 : ℚ)) (x₂ := (5832 : ℚ)) (y₂ := (397440 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (7168) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (460600) 81 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5832) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (174041) 25 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (73417400) 27889 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3450299328) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2691` has rank at least 2: `P₁ = (5733, 383292)`, `P₂ = (28561/4, 4470895/8)`. -/
theorem two_le_rank_E2691 : 2 ≤ Module.rank ℤ (E (2691 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2691) (x₁ := (5733 : ℚ)) (y₁ := (383292 : ℚ)) (x₂ := (28561 / 4 : ℚ)) (y₂ := (4470895 / 8 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (5733) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7452) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (17797) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (8140275) 1369 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (504729693) 187489 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11606519808) 841 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2696` has rank at least 2: `P₁ = (-2304, 67200)`, `P₂ = (-4158728/1681, 3672877824/68921)`. -/
theorem two_le_rank_E2696 : 2 ≤ Module.rank ℤ (E (2696 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2696) (x₁ := (-2304 : ℚ)) (y₁ := (67200 : ℚ)) (x₂ := (-4158728 / 1681 : ℚ)) (y₂ := (3672877824 / 68921 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (16513) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1685000) 49 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1527275912) 519841 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (183047953) 2916 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (57845768) 5041 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1504627153) 345744 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2698` has rank at least 2: `P₁ = (6498, 476520)`, `P₂ = (357446582/6241, 6750474851520/493039)`. -/
theorem two_le_rank_E2698 : 2 ≤ Module.rank ℤ (E (2698 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2698) (x₁ := (6498 : ℚ)) (y₁ := (476520 : ℚ)) (x₂ := (357446582 / 6241 : ℚ)) (y₂ := (6750474851520 / 493039 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (6498) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (163229) 25 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (357446582) 6241 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (13287110400) 4481689 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (192095747500) 48455521 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1206360040222) 84989961 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2706` has rank at least 2: `P₁ = (-656, 67240)`, `P₂ = (-528, 60984)`. -/
theorem two_le_rank_E2706 : 2 ≤ Module.rank ℤ (E (2706 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2706) (x₁ := (-656 : ℚ)) (y₁ := (67240 : ℚ)) (x₂ := (-528 : ℚ)) (y₂ := (60984 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (44649) 4 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (110946) 25 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (55473) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4018) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (228657) 64 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (19602) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2730` has rank at least 2: `P₁ = (-819, 74529)`, `P₂ = (-195, 38025)`. -/
theorem two_le_rank_E2730 : 2 ≤ Module.rank ℤ (E (2730 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2730) (x₁ := (-819 : ℚ)) (y₁ := (74529 : ℚ)) (x₂ := (-195 : ℚ)) (y₂ := (38025 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (9100) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5070) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (38220) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3150) 1 (by norm_num [Tr]) (by norm_num) 17 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (17745) 4 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (11466) 1 (by norm_num [Tr]) (by norm_num) 29 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2754` has rank at least 2: `P₁ = (-162, 34992)`, `P₂ = (-1296, 87480)`. -/
theorem two_le_rank_E2754 : 2 ≤ Module.rank ℤ (E (2754 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2754) (x₁ := (-162 : ℚ)) (y₁ := (34992 : ℚ)) (x₂ := (-1296 : ℚ)) (y₂ := (87480 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (46818) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (12393) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (12393) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7650) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (176418) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1323297) 64 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2756` has rank at least 2: `P₁ = (-1600, 89760)`, `P₂ = (811801/121, 666870645/1331)`. -/
theorem two_le_rank_E2756 : 2 ≤ Module.rank ℤ (E (2756 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2756) (x₁ := (-1600 : ℚ)) (y₁ := (89760 : ℚ)) (x₂ := (811801 / 121 : ℚ)) (y₂ := (666870645 / 1331 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (199121) 100 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3001284) 289 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (478325) 121 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (59554404) 9025 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (8125) 81 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (96374564) 625 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_2774` has rank at least 2: `P₁ = (3724, 151620)`, `P₂ = (-475, 59565)`. -/
theorem two_le_rank_E2774 : 2 ≤ Module.rank ℤ (E (2774 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2774) (x₁ := (3724 : ℚ)) (y₁ := (151620 : ℚ)) (x₂ := (-475 : ℚ)) (y₂ := (59565 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3724) 1 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (474354) 25 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (405004) 25 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (474354) 121 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (1825) 324 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (68376326) 25 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_2777` has rank at least 2: `P₁ = (-41267776/15625, 86119225368/1953125)`, `P₂ = (2925572863759225/670772466049, 122019707400536910179160/549367345101393343)`. -/
theorem two_le_rank_E2777 : 2 ≤ Module.rank ℤ (E (2777 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2777) (x₁ := (-41267776 / 15625 : ℚ)) (y₁ := (86119225368 / 1953125 : ℚ)) (x₂ := (2925572863759225 / 670772466049 : ℚ)) (y₂ := (122019707400536910179160 / 549367345101393343 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (5895151673) 41267776 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (235096379577) 2122849 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1062837725541152) 670772466049 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6648565660745478273) 531418862770576 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (683660343133700192118080401696) 155285265126300077174492025 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (773057352822585410372604554273) 123093327895876880107684624 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_2810` has rank at least 2: `P₁ = (-1600, 92400)`, `P₂ = (70278010/7921, 558825498000/704969)`. -/
theorem two_le_rank_E2810 : 2 ≤ Module.rank ℤ (E (2810 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2810) (x₁ := (-1600 : ℚ)) (y₁ := (92400 : ℚ)) (x₂ := (70278010 / 7921 : ℚ)) (y₂ := (558825498000 / 704969 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (34001) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1239210) 121 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (70278010) 7921 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1300131081) 240100 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (65039386090) 23068809 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6493136969) 3844 (by norm_num [Tr]) (by norm_num) 3 (by decide))⟩

/-- `E_2817` has rank at least 2: `P₁ = (-225, 42120)`, `P₂ = (-21411033719409216/8394028590025, 1468362941230395443163048/24319557362306981125)`. -/
theorem two_le_rank_E2817 : 2 ≤ Module.rank ℤ (E (2817 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2817) (x₁ := (-225 : ℚ)) (y₁ := (42120 : ℚ)) (x₂ := (-21411033719409216 / 8394028590025 : ℚ)) (y₂ := (1468362941230395443163048 / 24319557362306981125 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (811296) 25 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (52897) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (77726414250038713) 264333749622336 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (14102844836600517633) 248327202076801 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (9187234163815968) 450940556800321 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (44337951203241447937) 56711321998864 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2818` has rank at least 2: `P₁ = (1441602/289, 1428221760/4913)`, `P₂ = (-322144536349728400/141367748293489, 133017991942047857600515560/1680836656911646501513)`. -/
theorem two_le_rank_E2818 : 2 ≤ Module.rank ℤ (E (2818 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2818) (x₁ := (1441602 / 289 : ℚ)) (y₁ := (1428221760 / 4913 : ℚ)) (x₂ := (-322144536349728400 / 141367748293489 : ℚ)) (y₂ := (133017991942047857600515560 / 1680836656911646501513 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1441602) 289 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (794677409) 78400 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (53703878841462477609) 80536134087432100 (by norm_num [Tr]) (by norm_num) 13 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1015211061116459586418) 38114889170661801 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (810825036696870208209602018) 190109007714840384088801 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (336638055109322602642960809) 24405416337513307828900 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩

/-- `E_2833` has rank at least 2: `P₁ = (-364827381207025/11142037044961, 602873058414451417919040/37191774252931424209)`, `P₂ = (37953532961722225/13263938196961, 1039297286285335157349360/48306851731247856209)`. -/
theorem two_le_rank_E2833 : 2 ≤ Module.rank ℤ (E (2833 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2833) (x₁ := (-364827381207025 / 11142037044961 : ℚ)) (y₁ := (602873058414451417919040 / 37191774252931424209 : ℚ)) (x₂ := (37953532961722225 / 13263938196961 : ℚ)) (y₂ := (1039297286285335157349360 / 48306851731247856209 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (88391196585785493504) 364827381207025 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (45229154263852248577) 15600281783583744 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (376796049731712) 13263938196961 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (106988627276114093377) 188398024865856 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (7772587264630029553) 1007308360460510784 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (5715181757633884131697) 2743588868559841 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2849` has rank at least 2: `P₁ = (3388, 106722)`, `P₂ = (231361/36, 99752185/216)`. -/
theorem two_le_rank_E2849 : 2 ≤ Module.rank ℤ (E (2849 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2849) (x₁ := (3388 : ℚ)) (y₁ := (106722 : ℚ)) (x₂ := (231361 / 36 : ℚ)) (y₂ := (99752185 / 216 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3388) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (32967) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (128797) 36 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (25712225) 3481 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (74210752) 19321 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (18465183) 961 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2865` has rank at least 2: `P₁ = (4335, 214200)`, `P₂ = (93025/9, 27260900/27)`. -/
theorem two_le_rank_E2865 : 2 ≤ Module.rank ℤ (E (2865 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2865) (x₁ := (4335 : ℚ)) (y₁ := (214200 : ℚ)) (x₂ := (93025 / 9 : ℚ)) (y₂ := (27260900 / 27 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (4335) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (687600) 49 (by norm_num [Tr]) (by norm_num) 23 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (67240) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (34039065) 6724 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (698914140) 241081 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (53083148031) 109561 (by norm_num [Tr]) (by norm_num) 23 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2884` has rank at least 2: `P₁ = (3388, 103488)`, `P₂ = (21316, 3083520)`. -/
theorem two_le_rank_E2884 : 2 ≤ Module.rank ℤ (E (2884 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2884) (x₁ := (3388 : ℚ)) (y₁ := (103488 : ℚ)) (x₂ := (21316 : ℚ)) (y₂ := (3083520 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3388) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (323008) 9 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (18432) 1 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2181025) 576 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (236992) 81 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (48471388) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2892` has rank at least 2: `P₁ = (-112908/49, 28774080/343)`, `P₂ = (-129600/169, 169650720/2197)`. -/
theorem two_le_rank_E2892 : 2 ≤ Module.rank ℤ (E (2892 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2892) (x₁ := (-112908 / 49 : ℚ)) (y₁ := (28774080 / 343 : ℚ)) (x₂ := (-129600 / 169 : ℚ)) (y₂ := (169650720 / 2197 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (34151628) 9409 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2556769) 100 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (7212889) 900 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (149021868) 29929 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (115096908) 37249 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2237494369) 25600 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2907` has rank at least 2: `P₁ = (65025/16, 11587455/64)`, `P₂ = (80937/16, 18844245/64)`. -/
theorem two_le_rank_E2907 : 2 ≤ Module.rank ℤ (E (2907 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2907) (x₁ := (65025 / 16 : ℚ)) (y₁ := (11587455 / 64 : ℚ)) (x₂ := (80937 / 16 : ℚ)) (y₂ := (18844245 / 64 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (18513) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2119203) 121 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (80937) 16 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (269059) 25 (by norm_num [Tr]) (by norm_num) 11 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (167719977) 43264 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (328016475) 16129 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2914` has rank at least 2: `P₁ = (36848, 7051128)`, `P₂ = (-62775/196, 142232805/2744)`. -/
theorem two_le_rank_E2914 : 2 ≤ Module.rank ℤ (E (2914 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2914) (x₁ := (36848 : ℚ)) (y₁ := (7051128 : ℚ)) (x₂ := (-62775 / 196 : ℚ)) (y₂ := (142232805 / 2744 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (36848) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1232622) 361 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (53687536) 2025 (by norm_num [Tr]) (by norm_num) 13 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (1922206) 529 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (31490433857) 3952144 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (59034978) 9409 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩

/-- `E_2924` has rank at least 2: `P₁ = (25857/4, 3708159/8)`, `P₂ = (48841/16, 3099525/64)`. -/
theorem two_le_rank_E2924 : 2 ≤ Module.rank ℤ (E (2924 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2924) (x₁ := (25857 / 4 : ℚ)) (y₁ := (3708159 / 8 : ℚ)) (x₂ := (48841 / 16 : ℚ)) (y₂ := (3099525 / 64 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (25857) 4 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (379948) 49 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (2057) 16 (by norm_num [Tr]) (by norm_num) 3 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (16447500) 121 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (1289985857) 244036 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (344610104812) 33907329 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2929` has rank at least 2: `P₁ = (243049/81, 26020540/729)`, `P₂ = (-30306283569/12033961, 3133147400845020/41745810709)`. -/
theorem two_le_rank_E2929 : 2 ≤ Module.rank ℤ (E (2929 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2929) (x₁ := (243049 / 81 : ℚ)) (y₁ := (26020540 / 729 : ℚ)) (x₂ := (-30306283569 / 12033961 : ℚ)) (y₂ := (3133147400845020 / 41745810709 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (5800) 81 (by norm_num [Tr]) (by norm_num) 13 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (24255049) 100 (by norm_num [Tr]) (by norm_num) 17 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (17208965800) 36036009 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3310464644569) 85192900 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (644334994950307489) 37991690787600 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (866890319584068289) 219984634670641 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩

/-- `E_2945` has rank at least 2: `P₁ = (11495, 1191300)`, `P₂ = (-31/16, 262353/64)`. -/
theorem two_le_rank_E2945 : 2 ≤ Module.rank ℤ (E (2945 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2945) (x₁ := (11495 : ℚ)) (y₁ := (1191300 : ℚ)) (x₂ := (-31 / 16 : ℚ)) (y₂ := (262353 / 64 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (11495) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (44764) 9 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (4476400) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (144495) 49 (by norm_num [Tr]) (by norm_num) 11 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (19322145) 1849 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (9245) 4 (by norm_num [Tr]) (by norm_num) 3 (by decide)))⟩

/-- `E_2953` has rank at least 2: `P₁ = (-13875625/83521, 917269657800/24137569)`, `P₂ = (-626631365554366178304/212932341699105625, 1302897505495924149712322691744/98256761377759866800828125)`. -/
theorem two_le_rank_E2953 : 2 ≤ Module.rank ℤ (E (2953 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2953) (x₁ := (-13875625 / 83521 : ℚ)) (y₁ := (917269657800 / 24137569 : ℚ)) (x₂ := (-626631365554366178304 / 212932341699105625 : ℚ)) (y₂ := (1302897505495924149712322691744 / 98256761377759866800828125 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (687345855264) 13875625 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (384647648257) 116380944 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inr (Or.inl (not_isSquare_of_zmod (6372099993572838543913) 626631365554366178304 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3707256944957659487607337) 2157839483092732321 (by norm_num [Tr]) (by norm_num) 5 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (800640410032792837152) 3401285619339315841 (by norm_num [Tr]) (by norm_num) 5 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (30842067034746694674585697) 400320205016396418576 (by norm_num [Tr]) (by norm_num) 5 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2970` has rank at least 2: `P₁ = (-270, 48600)`, `P₂ = (-1350, 97200)`. -/
theorem two_le_rank_E2970 : 2 ≤ Module.rank ℤ (E (2970 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2970) (x₁ := (-270 : ℚ)) (y₁ := (48600 : ℚ)) (x₂ := (-1350 : ℚ)) (y₂ := (97200 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (32670) 1 (by norm_num [Tr]) (by norm_num) 23 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (3564) 1 (by norm_num [Tr]) (by norm_num) 13 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (6534) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (7920) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (3645) 1 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (29106) 1 (by norm_num [Tr]) (by norm_num) 23 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

/-- `E_2995` has rank at least 2: `P₁ = (4205, 191400)`, `P₂ = (6016858511445/162588001, 14710510333005309900/2073159600751)`. -/
theorem two_le_rank_E2995 : 2 ≤ Module.rank ℤ (E (2995 : ℚ)).Point :=
  two_le_rank_of_certificate (n := 2995) (x₁ := (4205 : ℚ)) (y₁ := (191400 : ℚ)) (x₂ := (6016858511445 / 162588001 : ℚ)) (y₂ := (14710510333005309900 / 2073159600751 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (4205) 1 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (2156400) 121 (by norm_num [Tr]) (by norm_num) 19 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inl (not_isSquare_of_zmod (6016858511445) 162588001 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (389578193508956) 110598148969 (by norm_num [Tr]) (by norm_num) 3 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩
    ⟨by norm_num,
      by norm_num,
      by norm_num,
      Or.inr (Or.inl (not_isSquare_of_zmod (1556885934248445) 15996976142884 (by norm_num [Tr]) (by norm_num) 7 (by decide))),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr])),
      Or.inl (not_isSquare_of_zmod (58329885045044039395) 311377186849689 (by norm_num [Tr]) (by norm_num) 7 (by decide)),
      Or.inl (not_isSquare_of_neg (by norm_num [Tr]))⟩

end CongruentNumberCurves
