/-
Adapted from `RankCertificates/SquareClassImageFinite.lean` of https://github.com/pmaronow/ec567-palomar
(commit b1f2ded85275), by P. M. Aronow, released under the Apache License 2.0.
Changes: removed the declarations specific to the rank-5, 6 and 7 families (actualImage5E_card_lowerBound, actualImage5Ep_card_lowerBound, actualImage6E_card_lowerBound, actualImage6Ep_card_lowerBound, actualImage7E_card_lowerBound, actualImage7Ep_card_lowerBound).
-/
module

public import RankCertificates.SquareClassIndependence

/-!
# Finiteness of genuine two-isogeny squareclass images

Mordell–Weil finite generation and exponent two imply that the actual Kummer
images are finite. This permits lower bounds from injective mask subgroups
to be expressed with natural cardinalities.
-/

@[expose] public section

namespace RankCertificates

/-- The actual additive Kummer image is finitely generated, because it is
an image of the genuine Mordell–Weil group. -/
theorem twoIsogenyImageSubgroup_addFG (a b : ℚ)
    [(twoTorsionModel a b).IsElliptic] :
    IsAddFG (twoIsogenyClassAddHom a b (twoTorsion_b_ne_zero a b)).range := by
  have : IsAddFG (twoTorsionModel a b).toAffine.Point :=
    rationalPoints_finitelyGenerated _
  exact IsAddFG.of_surjective
    (twoIsogenyClassAddHom a b (twoTorsion_b_ne_zero a b)).rangeRestrict
    (AddMonoidHom.rangeRestrict_surjective _)

/-- The actual Kummer image is finite over the binary field. -/
theorem twoIsogenyImageSubmodule_finite (a b : ℚ)
    [(twoTorsionModel a b).IsElliptic] :
    Module.Finite (ZMod 2) (AddSubgroup.toZModSubmodule 2
      (twoIsogenyClassAddHom a b (twoTorsion_b_ne_zero a b)).range) := by
  let S := AddSubgroup.toZModSubmodule 2
    (twoIsogenyClassAddHom a b (twoTorsion_b_ne_zero a b)).range
  have : IsAddFG S := twoIsogenyImageSubgroup_addFG a b
  have : Module.Finite ℤ S := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact Module.Finite.of_restrictScalars_finite ℤ (ZMod 2) S

/-- The genuine rational-point squareclass image is a finite set. -/
theorem twoIsogenyImage_finite (a b : ℚ)
    [(twoTorsionModel a b).IsElliptic] : (twoIsogenyImage a b).Finite := by
  let S := AddSubgroup.toZModSubmodule 2
    (twoIsogenyClassAddHom a b (twoTorsion_b_ne_zero a b)).range
  have : Module.Finite (ZMod 2) S := twoIsogenyImageSubmodule_finite a b
  have : Finite S := Module.finite_of_finite (ZMod 2)
  apply Set.finite_coe_iff.mp
  change Finite ↥((twoIsogenyClassAddHom a b (twoTorsion_b_ne_zero a b)).range :
    Set (Additive RationalSquareClasses))
  exact this

/-- A subgroup of known point classes gives an honest lower bound for the
finite actual Kummer image. -/
theorem twoIsogenyImage_card_lowerBound_of_closure (a b : ℚ)
    [(twoTorsionModel a b).IsElliptic] (s : Set RationalSquareClasses) (d : ℕ)
    (hcard : Nat.card (Subgroup.closure s) = 2 ^ d)
    (hmem : (Subgroup.closure s : Set RationalSquareClasses) ⊆ twoIsogenyImage a b) :
    2 ^ d ≤ Nat.card (twoIsogenyImage a b) := by
  rw [← hcard]
  have : Finite (twoIsogenyImage a b) := Set.finite_coe_iff.mpr
    (twoIsogenyImage_finite a b)
  exact Nat.card_le_card_of_injective (Set.inclusion hmem) (Set.inclusion_injective hmem)

end RankCertificates
