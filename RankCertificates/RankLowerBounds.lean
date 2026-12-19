/-
Adapted from `RankCertificates/RankLowerBounds.lean` of https://github.com/pmaronow/ec567-palomar
(commit b1f2ded85275), by P. M. Aronow, released under the Apache License 2.0.
Changes: removed the declarations specific to the rank-5, 6 and 7 families (rank_lowerBound, rank_lowerBound, rank_lowerBound) and the imports of PrimeSpecializations.
-/
module

public import RankCertificates.TwoIsogenyRank

/-!
The actual isogeny formula and witnessed, independent prime squareclasses
give genuine Mordell–Weil rank lower bounds on the concrete specializations.
Exactness additionally requires the local descent upper bounds.
-/

@[expose] public section

namespace RankCertificates

theorem rank_lowerBound_of_twoIsogeny_images (a b : ℚ) (r d d' : ℕ)
    [(twoTorsionModel a b).IsElliptic]
    (hE : 2 ^ d ≤ Nat.card (twoIsogenyImage a b))
    (hEp : 2 ^ d' ≤ Nat.card (twoIsogenyImage (-2 * a) (a ^ 2 - 4 * b)))
    (hd : r + 2 = d + d') :
    r ≤ Module.finrank ℤ (twoTorsionModel a b).toAffine.Point := by
  have hi := (twoIsogenyRankIdentity_of_isElliptic a b).cardinalityFormula
  have hb := Nat.mul_le_mul hE hEp
  rw [← pow_add, ← hd, ← hi] at hb
  have hp : 2 ^ (r + 2) ≤
      2 ^ (Module.finrank ℤ (twoTorsionModel a b).toAffine.Point + 2) := by
    simpa only [pow_add, show (2 : ℕ) ^ 2 = 4 from rfl] using hb
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hp
  omega

end RankCertificates
