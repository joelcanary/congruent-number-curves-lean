/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
The points used come from the LMFDB congruent-number data of Randall L. Rathbun (CC BY-SA 4.0); the definition
`congruentNumber` is from google-deepmind/formal-conjectures (Apache License 2.0, see LICENSES/Apache-2.0.txt).
-/

module

public import Mathlib

/-!
# Congruent-number curves: torsion, rank and certified lower bounds

For a rational `n`, `E_n` is the elliptic curve `y² = x³ - n² x` over `ℚ`, and `(E n).Point` is Mathlib's group of its
rational points (with the point at infinity). A natural number `n` is *congruent* if it is the area of a right triangle
with rational sides.

* `isOfFinAddOrder_iff`, `isOfFinAddOrder_some_iff`: for every rational `n ≠ 0`, a point of `E_n(ℚ)` has finite
  order exactly when `2 P = 0`, and the points of finite order are `O`, `(0, 0)`, `(n, 0)` and `(-n, 0)`.
* `congruentNumber_iff_rank`: for every natural `n ≠ 0`, `n` is congruent if and only if `E_n(ℚ)` has positive rank.
* `two_le_rank_E…`: the rank of `E_n(ℚ)` is at least 2 for 229 values of `n` up to 3000, and (`three_le_rank_E…`) at
  least 3 for `n = 1254`, `2605` and `2774`. These are all the `n ≤ 3000` whose curve has rank at least 2 in the
  LMFDB data, where the points come from; that the list is complete is not part of what is proved here.

Rank is `Module.rank ℤ (E n).Point`. Only lower bounds are stated; nothing is claimed about the exact rank.
-/

@[expose] public section

open WeierstrassCurve

namespace CongruentNumberCurves

/-- The congruent-number curve `y² = x³ - n² x`. -/
abbrev E (n : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -n ^ 2, 0⟩

/-- A natural number `n` is congruent if there is a right triangle with rational sides `a`, `b`,
hypotenuse `c`, and area `ab/2 = n` (formal-conjectures' definition, copied verbatim; Apache License 2.0). -/
def congruentNumber (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b

/-- **The torsion of `E_n(ℚ)` is its 2-torsion**, for every `n ≠ 0`. -/
theorem isOfFinAddOrder_iff {n : ℚ} (hn : n ≠ 0) (P : (E n).Point) :
    IsOfFinAddOrder P ↔ 2 • P = 0 := by
  sorry

/-- The torsion points, one by one: `O`, `(0, 0)`, `(n, 0)` and `(-n, 0)`. -/
theorem isOfFinAddOrder_some_iff {n : ℚ} (hn : n ≠ 0) {x y : ℚ} (hP : (E n).Nonsingular x y) :
    IsOfFinAddOrder (Affine.Point.some x y hP) ↔ y = 0 ∧ (x = 0 ∨ x = n ∨ x = -n) := by
  sorry

/-- **`n` is a congruent number if and only if `E_n(ℚ)` has positive rank.** -/
theorem congruentNumber_iff_rank {n : ℕ} (hn : n ≠ 0) :
    congruentNumber n ↔ Module.rank ℤ (E (n : ℚ)).Point ≠ 0 := by
  sorry

/-! ### Certified lower bounds for the rank

`two_le_rank_E<n>`: `2 ≤ rank E_n(ℚ)`; `three_le_rank_E<n>`: `3 ≤ rank E_n(ℚ)`. The points used are in the docstrings of
the proofs (`CongruentNumberCurves/Rank2Upto*.lean`, `CongruentNumberCurves/Rank3.lean`). -/

theorem two_le_rank_E34 : 2 ≤ Module.rank ℤ (E (34 : ℚ)).Point := by sorry
theorem two_le_rank_E41 : 2 ≤ Module.rank ℤ (E (41 : ℚ)).Point := by sorry
theorem two_le_rank_E65 : 2 ≤ Module.rank ℤ (E (65 : ℚ)).Point := by sorry
theorem two_le_rank_E136 : 2 ≤ Module.rank ℤ (E (136 : ℚ)).Point := by sorry
theorem two_le_rank_E137 : 2 ≤ Module.rank ℤ (E (137 : ℚ)).Point := by sorry
theorem two_le_rank_E138 : 2 ≤ Module.rank ℤ (E (138 : ℚ)).Point := by sorry
theorem two_le_rank_E145 : 2 ≤ Module.rank ℤ (E (145 : ℚ)).Point := by sorry
theorem two_le_rank_E154 : 2 ≤ Module.rank ℤ (E (154 : ℚ)).Point := by sorry
theorem two_le_rank_E161 : 2 ≤ Module.rank ℤ (E (161 : ℚ)).Point := by sorry
theorem two_le_rank_E164 : 2 ≤ Module.rank ℤ (E (164 : ℚ)).Point := by sorry
theorem two_le_rank_E194 : 2 ≤ Module.rank ℤ (E (194 : ℚ)).Point := by sorry
theorem two_le_rank_E210 : 2 ≤ Module.rank ℤ (E (210 : ℚ)).Point := by sorry
theorem two_le_rank_E219 : 2 ≤ Module.rank ℤ (E (219 : ℚ)).Point := by sorry
theorem two_le_rank_E226 : 2 ≤ Module.rank ℤ (E (226 : ℚ)).Point := by sorry
theorem two_le_rank_E257 : 2 ≤ Module.rank ℤ (E (257 : ℚ)).Point := by sorry
theorem two_le_rank_E260 : 2 ≤ Module.rank ℤ (E (260 : ℚ)).Point := by sorry
theorem two_le_rank_E265 : 2 ≤ Module.rank ℤ (E (265 : ℚ)).Point := by sorry
theorem two_le_rank_E291 : 2 ≤ Module.rank ℤ (E (291 : ℚ)).Point := by sorry
theorem two_le_rank_E299 : 2 ≤ Module.rank ℤ (E (299 : ℚ)).Point := by sorry
theorem two_le_rank_E306 : 2 ≤ Module.rank ℤ (E (306 : ℚ)).Point := by sorry
theorem two_le_rank_E313 : 2 ≤ Module.rank ℤ (E (313 : ℚ)).Point := by sorry
theorem two_le_rank_E323 : 2 ≤ Module.rank ℤ (E (323 : ℚ)).Point := by sorry
theorem two_le_rank_E330 : 2 ≤ Module.rank ℤ (E (330 : ℚ)).Point := by sorry
theorem two_le_rank_E353 : 2 ≤ Module.rank ℤ (E (353 : ℚ)).Point := by sorry
theorem two_le_rank_E369 : 2 ≤ Module.rank ℤ (E (369 : ℚ)).Point := by sorry
theorem two_le_rank_E371 : 2 ≤ Module.rank ℤ (E (371 : ℚ)).Point := by sorry
theorem two_le_rank_E386 : 2 ≤ Module.rank ℤ (E (386 : ℚ)).Point := by sorry
theorem two_le_rank_E395 : 2 ≤ Module.rank ℤ (E (395 : ℚ)).Point := by sorry
theorem two_le_rank_E410 : 2 ≤ Module.rank ℤ (E (410 : ℚ)).Point := by sorry
theorem two_le_rank_E426 : 2 ≤ Module.rank ℤ (E (426 : ℚ)).Point := by sorry
theorem two_le_rank_E434 : 2 ≤ Module.rank ℤ (E (434 : ℚ)).Point := by sorry
theorem two_le_rank_E442 : 2 ≤ Module.rank ℤ (E (442 : ℚ)).Point := by sorry
theorem two_le_rank_E457 : 2 ≤ Module.rank ℤ (E (457 : ℚ)).Point := by sorry
theorem two_le_rank_E465 : 2 ≤ Module.rank ℤ (E (465 : ℚ)).Point := by sorry
theorem two_le_rank_E505 : 2 ≤ Module.rank ℤ (E (505 : ℚ)).Point := by sorry
theorem two_le_rank_E514 : 2 ≤ Module.rank ℤ (E (514 : ℚ)).Point := by sorry
theorem two_le_rank_E544 : 2 ≤ Module.rank ℤ (E (544 : ℚ)).Point := by sorry
theorem two_le_rank_E546 : 2 ≤ Module.rank ℤ (E (546 : ℚ)).Point := by sorry
theorem two_le_rank_E548 : 2 ≤ Module.rank ℤ (E (548 : ℚ)).Point := by sorry
theorem two_le_rank_E552 : 2 ≤ Module.rank ℤ (E (552 : ℚ)).Point := by sorry
theorem two_le_rank_E561 : 2 ≤ Module.rank ℤ (E (561 : ℚ)).Point := by sorry
theorem two_le_rank_E580 : 2 ≤ Module.rank ℤ (E (580 : ℚ)).Point := by sorry
theorem two_le_rank_E585 : 2 ≤ Module.rank ℤ (E (585 : ℚ)).Point := by sorry
theorem two_le_rank_E602 : 2 ≤ Module.rank ℤ (E (602 : ℚ)).Point := by sorry
theorem two_le_rank_E609 : 2 ≤ Module.rank ℤ (E (609 : ℚ)).Point := by sorry
theorem two_le_rank_E616 : 2 ≤ Module.rank ℤ (E (616 : ℚ)).Point := by sorry
theorem two_le_rank_E644 : 2 ≤ Module.rank ℤ (E (644 : ℚ)).Point := by sorry
theorem two_le_rank_E651 : 2 ≤ Module.rank ℤ (E (651 : ℚ)).Point := by sorry
theorem two_le_rank_E656 : 2 ≤ Module.rank ℤ (E (656 : ℚ)).Point := by sorry
theorem two_le_rank_E658 : 2 ≤ Module.rank ℤ (E (658 : ℚ)).Point := by sorry
theorem two_le_rank_E674 : 2 ≤ Module.rank ℤ (E (674 : ℚ)).Point := by sorry
theorem two_le_rank_E689 : 2 ≤ Module.rank ℤ (E (689 : ℚ)).Point := by sorry
theorem two_le_rank_E721 : 2 ≤ Module.rank ℤ (E (721 : ℚ)).Point := by sorry
theorem two_le_rank_E723 : 2 ≤ Module.rank ℤ (E (723 : ℚ)).Point := by sorry
theorem two_le_rank_E731 : 2 ≤ Module.rank ℤ (E (731 : ℚ)).Point := by sorry
theorem two_le_rank_E761 : 2 ≤ Module.rank ℤ (E (761 : ℚ)).Point := by sorry
theorem two_le_rank_E776 : 2 ≤ Module.rank ℤ (E (776 : ℚ)).Point := by sorry
theorem two_le_rank_E777 : 2 ≤ Module.rank ℤ (E (777 : ℚ)).Point := by sorry
theorem two_le_rank_E793 : 2 ≤ Module.rank ℤ (E (793 : ℚ)).Point := by sorry
theorem two_le_rank_E840 : 2 ≤ Module.rank ℤ (E (840 : ℚ)).Point := by sorry
theorem two_le_rank_E850 : 2 ≤ Module.rank ℤ (E (850 : ℚ)).Point := by sorry
theorem two_le_rank_E866 : 2 ≤ Module.rank ℤ (E (866 : ℚ)).Point := by sorry
theorem two_le_rank_E876 : 2 ≤ Module.rank ℤ (E (876 : ℚ)).Point := by sorry
theorem two_le_rank_E889 : 2 ≤ Module.rank ℤ (E (889 : ℚ)).Point := by sorry
theorem two_le_rank_E890 : 2 ≤ Module.rank ℤ (E (890 : ℚ)).Point := by sorry
theorem two_le_rank_E904 : 2 ≤ Module.rank ℤ (E (904 : ℚ)).Point := by sorry
theorem two_le_rank_E905 : 2 ≤ Module.rank ℤ (E (905 : ℚ)).Point := by sorry
theorem two_le_rank_E915 : 2 ≤ Module.rank ℤ (E (915 : ℚ)).Point := by sorry
theorem two_le_rank_E985 : 2 ≤ Module.rank ℤ (E (985 : ℚ)).Point := by sorry
theorem two_le_rank_E987 : 2 ≤ Module.rank ℤ (E (987 : ℚ)).Point := by sorry
theorem two_le_rank_E995 : 2 ≤ Module.rank ℤ (E (995 : ℚ)).Point := by sorry
theorem two_le_rank_E1003 : 2 ≤ Module.rank ℤ (E (1003 : ℚ)).Point := by sorry
theorem two_le_rank_E1025 : 2 ≤ Module.rank ℤ (E (1025 : ℚ)).Point := by sorry
theorem two_le_rank_E1028 : 2 ≤ Module.rank ℤ (E (1028 : ℚ)).Point := by sorry
theorem two_le_rank_E1040 : 2 ≤ Module.rank ℤ (E (1040 : ℚ)).Point := by sorry
theorem two_le_rank_E1057 : 2 ≤ Module.rank ℤ (E (1057 : ℚ)).Point := by sorry
theorem two_le_rank_E1060 : 2 ≤ Module.rank ℤ (E (1060 : ℚ)).Point := by sorry
theorem two_le_rank_E1073 : 2 ≤ Module.rank ℤ (E (1073 : ℚ)).Point := by sorry
theorem two_le_rank_E1081 : 2 ≤ Module.rank ℤ (E (1081 : ℚ)).Point := by sorry
theorem two_le_rank_E1105 : 2 ≤ Module.rank ℤ (E (1105 : ℚ)).Point := by sorry
theorem two_le_rank_E1113 : 2 ≤ Module.rank ℤ (E (1113 : ℚ)).Point := by sorry
theorem two_le_rank_E1122 : 2 ≤ Module.rank ℤ (E (1122 : ℚ)).Point := by sorry
theorem two_le_rank_E1131 : 2 ≤ Module.rank ℤ (E (1131 : ℚ)).Point := by sorry
theorem two_le_rank_E1145 : 2 ≤ Module.rank ℤ (E (1145 : ℚ)).Point := by sorry
theorem two_le_rank_E1146 : 2 ≤ Module.rank ℤ (E (1146 : ℚ)).Point := by sorry
theorem two_le_rank_E1154 : 2 ≤ Module.rank ℤ (E (1154 : ℚ)).Point := by sorry
theorem two_le_rank_E1155 : 2 ≤ Module.rank ℤ (E (1155 : ℚ)).Point := by sorry
theorem two_le_rank_E1164 : 2 ≤ Module.rank ℤ (E (1164 : ℚ)).Point := by sorry
theorem two_le_rank_E1169 : 2 ≤ Module.rank ℤ (E (1169 : ℚ)).Point := by sorry
theorem two_le_rank_E1178 : 2 ≤ Module.rank ℤ (E (1178 : ℚ)).Point := by sorry
theorem two_le_rank_E1185 : 2 ≤ Module.rank ℤ (E (1185 : ℚ)).Point := by sorry
theorem two_le_rank_E1186 : 2 ≤ Module.rank ℤ (E (1186 : ℚ)).Point := by sorry
theorem two_le_rank_E1195 : 2 ≤ Module.rank ℤ (E (1195 : ℚ)).Point := by sorry
theorem two_le_rank_E1196 : 2 ≤ Module.rank ℤ (E (1196 : ℚ)).Point := by sorry
theorem two_le_rank_E1201 : 2 ≤ Module.rank ℤ (E (1201 : ℚ)).Point := by sorry
theorem two_le_rank_E1217 : 2 ≤ Module.rank ℤ (E (1217 : ℚ)).Point := by sorry
theorem two_le_rank_E1224 : 2 ≤ Module.rank ℤ (E (1224 : ℚ)).Point := by sorry
theorem two_le_rank_E1233 : 2 ≤ Module.rank ℤ (E (1233 : ℚ)).Point := by sorry
theorem two_le_rank_E1241 : 2 ≤ Module.rank ℤ (E (1241 : ℚ)).Point := by sorry
theorem two_le_rank_E1242 : 2 ≤ Module.rank ℤ (E (1242 : ℚ)).Point := by sorry
theorem two_le_rank_E1249 : 2 ≤ Module.rank ℤ (E (1249 : ℚ)).Point := by sorry
theorem two_le_rank_E1252 : 2 ≤ Module.rank ℤ (E (1252 : ℚ)).Point := by sorry
theorem two_le_rank_E1254 : 2 ≤ Module.rank ℤ (E (1254 : ℚ)).Point := by sorry
theorem two_le_rank_E1282 : 2 ≤ Module.rank ℤ (E (1282 : ℚ)).Point := by sorry
theorem two_le_rank_E1292 : 2 ≤ Module.rank ℤ (E (1292 : ℚ)).Point := by sorry
theorem two_le_rank_E1305 : 2 ≤ Module.rank ℤ (E (1305 : ℚ)).Point := by sorry
theorem two_le_rank_E1320 : 2 ≤ Module.rank ℤ (E (1320 : ℚ)).Point := by sorry
theorem two_le_rank_E1321 : 2 ≤ Module.rank ℤ (E (1321 : ℚ)).Point := by sorry
theorem two_le_rank_E1330 : 2 ≤ Module.rank ℤ (E (1330 : ℚ)).Point := by sorry
theorem two_le_rank_E1339 : 2 ≤ Module.rank ℤ (E (1339 : ℚ)).Point := by sorry
theorem two_le_rank_E1346 : 2 ≤ Module.rank ℤ (E (1346 : ℚ)).Point := by sorry
theorem two_le_rank_E1379 : 2 ≤ Module.rank ℤ (E (1379 : ℚ)).Point := by sorry
theorem two_le_rank_E1386 : 2 ≤ Module.rank ℤ (E (1386 : ℚ)).Point := by sorry
theorem two_le_rank_E1387 : 2 ≤ Module.rank ℤ (E (1387 : ℚ)).Point := by sorry
theorem two_le_rank_E1393 : 2 ≤ Module.rank ℤ (E (1393 : ℚ)).Point := by sorry
theorem two_le_rank_E1411 : 2 ≤ Module.rank ℤ (E (1411 : ℚ)).Point := by sorry
theorem two_le_rank_E1412 : 2 ≤ Module.rank ℤ (E (1412 : ℚ)).Point := by sorry
theorem two_le_rank_E1419 : 2 ≤ Module.rank ℤ (E (1419 : ℚ)).Point := by sorry
theorem two_le_rank_E1434 : 2 ≤ Module.rank ℤ (E (1434 : ℚ)).Point := by sorry
theorem two_le_rank_E1443 : 2 ≤ Module.rank ℤ (E (1443 : ℚ)).Point := by sorry
theorem two_le_rank_E1449 : 2 ≤ Module.rank ℤ (E (1449 : ℚ)).Point := by sorry
theorem two_le_rank_E1476 : 2 ≤ Module.rank ℤ (E (1476 : ℚ)).Point := by sorry
theorem two_le_rank_E1482 : 2 ≤ Module.rank ℤ (E (1482 : ℚ)).Point := by sorry
theorem two_le_rank_E1484 : 2 ≤ Module.rank ℤ (E (1484 : ℚ)).Point := by sorry
theorem two_le_rank_E1513 : 2 ≤ Module.rank ℤ (E (1513 : ℚ)).Point := by sorry
theorem two_le_rank_E1544 : 2 ≤ Module.rank ℤ (E (1544 : ℚ)).Point := by sorry
theorem two_le_rank_E1561 : 2 ≤ Module.rank ℤ (E (1561 : ℚ)).Point := by sorry
theorem two_le_rank_E1580 : 2 ≤ Module.rank ℤ (E (1580 : ℚ)).Point := by sorry
theorem two_le_rank_E1595 : 2 ≤ Module.rank ℤ (E (1595 : ℚ)).Point := by sorry
theorem two_le_rank_E1610 : 2 ≤ Module.rank ℤ (E (1610 : ℚ)).Point := by sorry
theorem two_le_rank_E1625 : 2 ≤ Module.rank ℤ (E (1625 : ℚ)).Point := by sorry
theorem two_le_rank_E1633 : 2 ≤ Module.rank ℤ (E (1633 : ℚ)).Point := by sorry
theorem two_le_rank_E1635 : 2 ≤ Module.rank ℤ (E (1635 : ℚ)).Point := by sorry
theorem two_le_rank_E1640 : 2 ≤ Module.rank ℤ (E (1640 : ℚ)).Point := by sorry
theorem two_le_rank_E1649 : 2 ≤ Module.rank ℤ (E (1649 : ℚ)).Point := by sorry
theorem two_le_rank_E1651 : 2 ≤ Module.rank ℤ (E (1651 : ℚ)).Point := by sorry
theorem two_le_rank_E1659 : 2 ≤ Module.rank ℤ (E (1659 : ℚ)).Point := by sorry
theorem two_le_rank_E1666 : 2 ≤ Module.rank ℤ (E (1666 : ℚ)).Point := by sorry
theorem two_le_rank_E1704 : 2 ≤ Module.rank ℤ (E (1704 : ℚ)).Point := by sorry
theorem two_le_rank_E1705 : 2 ≤ Module.rank ℤ (E (1705 : ℚ)).Point := by sorry
theorem two_le_rank_E1731 : 2 ≤ Module.rank ℤ (E (1731 : ℚ)).Point := by sorry
theorem two_le_rank_E1736 : 2 ≤ Module.rank ℤ (E (1736 : ℚ)).Point := by sorry
theorem two_le_rank_E1745 : 2 ≤ Module.rank ℤ (E (1745 : ℚ)).Point := by sorry
theorem two_le_rank_E1746 : 2 ≤ Module.rank ℤ (E (1746 : ℚ)).Point := by sorry
theorem two_le_rank_E1762 : 2 ≤ Module.rank ℤ (E (1762 : ℚ)).Point := by sorry
theorem two_le_rank_E1768 : 2 ≤ Module.rank ℤ (E (1768 : ℚ)).Point := by sorry
theorem two_le_rank_E1770 : 2 ≤ Module.rank ℤ (E (1770 : ℚ)).Point := by sorry
theorem two_le_rank_E1785 : 2 ≤ Module.rank ℤ (E (1785 : ℚ)).Point := by sorry
theorem two_le_rank_E1794 : 2 ≤ Module.rank ℤ (E (1794 : ℚ)).Point := by sorry
theorem two_le_rank_E1828 : 2 ≤ Module.rank ℤ (E (1828 : ℚ)).Point := by sorry
theorem two_le_rank_E1858 : 2 ≤ Module.rank ℤ (E (1858 : ℚ)).Point := by sorry
theorem two_le_rank_E1860 : 2 ≤ Module.rank ℤ (E (1860 : ℚ)).Point := by sorry
theorem two_le_rank_E1890 : 2 ≤ Module.rank ℤ (E (1890 : ℚ)).Point := by sorry
theorem two_le_rank_E1939 : 2 ≤ Module.rank ℤ (E (1939 : ℚ)).Point := by sorry
theorem two_le_rank_E1971 : 2 ≤ Module.rank ℤ (E (1971 : ℚ)).Point := by sorry
theorem two_le_rank_E1995 : 2 ≤ Module.rank ℤ (E (1995 : ℚ)).Point := by sorry
theorem two_le_rank_E2009 : 2 ≤ Module.rank ℤ (E (2009 : ℚ)).Point := by sorry
theorem two_le_rank_E2020 : 2 ≤ Module.rank ℤ (E (2020 : ℚ)).Point := by sorry
theorem two_le_rank_E2034 : 2 ≤ Module.rank ℤ (E (2034 : ℚ)).Point := by sorry
theorem two_le_rank_E2035 : 2 ≤ Module.rank ℤ (E (2035 : ℚ)).Point := by sorry
theorem two_le_rank_E2056 : 2 ≤ Module.rank ℤ (E (2056 : ℚ)).Point := by sorry
theorem two_le_rank_E2059 : 2 ≤ Module.rank ℤ (E (2059 : ℚ)).Point := by sorry
theorem two_le_rank_E2113 : 2 ≤ Module.rank ℤ (E (2113 : ℚ)).Point := by sorry
theorem two_le_rank_E2130 : 2 ≤ Module.rank ℤ (E (2130 : ℚ)).Point := by sorry
theorem two_le_rank_E2139 : 2 ≤ Module.rank ℤ (E (2139 : ℚ)).Point := by sorry
theorem two_le_rank_E2145 : 2 ≤ Module.rank ℤ (E (2145 : ℚ)).Point := by sorry
theorem two_le_rank_E2154 : 2 ≤ Module.rank ℤ (E (2154 : ℚ)).Point := by sorry
theorem two_le_rank_E2170 : 2 ≤ Module.rank ℤ (E (2170 : ℚ)).Point := by sorry
theorem two_le_rank_E2176 : 2 ≤ Module.rank ℤ (E (2176 : ℚ)).Point := by sorry
theorem two_le_rank_E2184 : 2 ≤ Module.rank ℤ (E (2184 : ℚ)).Point := by sorry
theorem two_le_rank_E2192 : 2 ≤ Module.rank ℤ (E (2192 : ℚ)).Point := by sorry
theorem two_le_rank_E2195 : 2 ≤ Module.rank ℤ (E (2195 : ℚ)).Point := by sorry
theorem two_le_rank_E2201 : 2 ≤ Module.rank ℤ (E (2201 : ℚ)).Point := by sorry
theorem two_le_rank_E2208 : 2 ≤ Module.rank ℤ (E (2208 : ℚ)).Point := by sorry
theorem two_le_rank_E2244 : 2 ≤ Module.rank ℤ (E (2244 : ℚ)).Point := by sorry
theorem two_le_rank_E2249 : 2 ≤ Module.rank ℤ (E (2249 : ℚ)).Point := by sorry
theorem two_le_rank_E2257 : 2 ≤ Module.rank ℤ (E (2257 : ℚ)).Point := by sorry
theorem two_le_rank_E2273 : 2 ≤ Module.rank ℤ (E (2273 : ℚ)).Point := by sorry
theorem two_le_rank_E2282 : 2 ≤ Module.rank ℤ (E (2282 : ℚ)).Point := by sorry
theorem two_le_rank_E2298 : 2 ≤ Module.rank ℤ (E (2298 : ℚ)).Point := by sorry
theorem two_le_rank_E2306 : 2 ≤ Module.rank ℤ (E (2306 : ℚ)).Point := by sorry
theorem two_le_rank_E2313 : 2 ≤ Module.rank ℤ (E (2313 : ℚ)).Point := by sorry
theorem two_le_rank_E2320 : 2 ≤ Module.rank ℤ (E (2320 : ℚ)).Point := by sorry
theorem two_le_rank_E2329 : 2 ≤ Module.rank ℤ (E (2329 : ℚ)).Point := by sorry
theorem two_le_rank_E2337 : 2 ≤ Module.rank ℤ (E (2337 : ℚ)).Point := by sorry
theorem two_le_rank_E2340 : 2 ≤ Module.rank ℤ (E (2340 : ℚ)).Point := by sorry
theorem two_le_rank_E2379 : 2 ≤ Module.rank ℤ (E (2379 : ℚ)).Point := by sorry
theorem two_le_rank_E2385 : 2 ≤ Module.rank ℤ (E (2385 : ℚ)).Point := by sorry
theorem two_le_rank_E2408 : 2 ≤ Module.rank ℤ (E (2408 : ℚ)).Point := by sorry
theorem two_le_rank_E2418 : 2 ≤ Module.rank ℤ (E (2418 : ℚ)).Point := by sorry
theorem two_le_rank_E2434 : 2 ≤ Module.rank ℤ (E (2434 : ℚ)).Point := by sorry
theorem two_le_rank_E2436 : 2 ≤ Module.rank ℤ (E (2436 : ℚ)).Point := by sorry
theorem two_le_rank_E2464 : 2 ≤ Module.rank ℤ (E (2464 : ℚ)).Point := by sorry
theorem two_le_rank_E2465 : 2 ≤ Module.rank ℤ (E (2465 : ℚ)).Point := by sorry
theorem two_le_rank_E2530 : 2 ≤ Module.rank ℤ (E (2530 : ℚ)).Point := by sorry
theorem two_le_rank_E2569 : 2 ≤ Module.rank ℤ (E (2569 : ℚ)).Point := by sorry
theorem two_le_rank_E2576 : 2 ≤ Module.rank ℤ (E (2576 : ℚ)).Point := by sorry
theorem two_le_rank_E2594 : 2 ≤ Module.rank ℤ (E (2594 : ℚ)).Point := by sorry
theorem two_le_rank_E2604 : 2 ≤ Module.rank ℤ (E (2604 : ℚ)).Point := by sorry
theorem two_le_rank_E2605 : 2 ≤ Module.rank ℤ (E (2605 : ℚ)).Point := by sorry
theorem two_le_rank_E2611 : 2 ≤ Module.rank ℤ (E (2611 : ℚ)).Point := by sorry
theorem two_le_rank_E2619 : 2 ≤ Module.rank ℤ (E (2619 : ℚ)).Point := by sorry
theorem two_le_rank_E2624 : 2 ≤ Module.rank ℤ (E (2624 : ℚ)).Point := by sorry
theorem two_le_rank_E2632 : 2 ≤ Module.rank ℤ (E (2632 : ℚ)).Point := by sorry
theorem two_le_rank_E2691 : 2 ≤ Module.rank ℤ (E (2691 : ℚ)).Point := by sorry
theorem two_le_rank_E2696 : 2 ≤ Module.rank ℤ (E (2696 : ℚ)).Point := by sorry
theorem two_le_rank_E2698 : 2 ≤ Module.rank ℤ (E (2698 : ℚ)).Point := by sorry
theorem two_le_rank_E2706 : 2 ≤ Module.rank ℤ (E (2706 : ℚ)).Point := by sorry
theorem two_le_rank_E2730 : 2 ≤ Module.rank ℤ (E (2730 : ℚ)).Point := by sorry
theorem two_le_rank_E2754 : 2 ≤ Module.rank ℤ (E (2754 : ℚ)).Point := by sorry
theorem two_le_rank_E2756 : 2 ≤ Module.rank ℤ (E (2756 : ℚ)).Point := by sorry
theorem two_le_rank_E2774 : 2 ≤ Module.rank ℤ (E (2774 : ℚ)).Point := by sorry
theorem two_le_rank_E2777 : 2 ≤ Module.rank ℤ (E (2777 : ℚ)).Point := by sorry
theorem two_le_rank_E2810 : 2 ≤ Module.rank ℤ (E (2810 : ℚ)).Point := by sorry
theorem two_le_rank_E2817 : 2 ≤ Module.rank ℤ (E (2817 : ℚ)).Point := by sorry
theorem two_le_rank_E2818 : 2 ≤ Module.rank ℤ (E (2818 : ℚ)).Point := by sorry
theorem two_le_rank_E2833 : 2 ≤ Module.rank ℤ (E (2833 : ℚ)).Point := by sorry
theorem two_le_rank_E2849 : 2 ≤ Module.rank ℤ (E (2849 : ℚ)).Point := by sorry
theorem two_le_rank_E2865 : 2 ≤ Module.rank ℤ (E (2865 : ℚ)).Point := by sorry
theorem two_le_rank_E2884 : 2 ≤ Module.rank ℤ (E (2884 : ℚ)).Point := by sorry
theorem two_le_rank_E2892 : 2 ≤ Module.rank ℤ (E (2892 : ℚ)).Point := by sorry
theorem two_le_rank_E2907 : 2 ≤ Module.rank ℤ (E (2907 : ℚ)).Point := by sorry
theorem two_le_rank_E2914 : 2 ≤ Module.rank ℤ (E (2914 : ℚ)).Point := by sorry
theorem two_le_rank_E2924 : 2 ≤ Module.rank ℤ (E (2924 : ℚ)).Point := by sorry
theorem two_le_rank_E2929 : 2 ≤ Module.rank ℤ (E (2929 : ℚ)).Point := by sorry
theorem two_le_rank_E2945 : 2 ≤ Module.rank ℤ (E (2945 : ℚ)).Point := by sorry
theorem two_le_rank_E2953 : 2 ≤ Module.rank ℤ (E (2953 : ℚ)).Point := by sorry
theorem two_le_rank_E2970 : 2 ≤ Module.rank ℤ (E (2970 : ℚ)).Point := by sorry
theorem two_le_rank_E2995 : 2 ≤ Module.rank ℤ (E (2995 : ℚ)).Point := by sorry
theorem three_le_rank_E1254 : 3 ≤ Module.rank ℤ (E (1254 : ℚ)).Point := by sorry
theorem three_le_rank_E2605 : 3 ≤ Module.rank ℤ (E (2605 : ℚ)).Point := by sorry
theorem three_le_rank_E2774 : 3 ≤ Module.rank ℤ (E (2774 : ℚ)).Point := by sorry

end CongruentNumberCurves
