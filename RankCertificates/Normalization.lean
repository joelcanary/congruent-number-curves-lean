/-
Adapted from `RankCertificates/Normalization.lean` of https://github.com/pmaronow/ec567-palomar
(commit b1f2ded85275), by P. M. Aronow, released under the Apache License 2.0.
Changes: kept only the generic scaling lemmas; dropped the rank-5/6/7 normalizations and the import of Geometric.
-/
module

public import RankCertificates.MordellWeil
public import RankCertificates.Common
public import EllipticCurves.VariableChange

/-!
Homogeneous parameter normalization preserves the actual rational point group,
and therefore its Mordell–Weil rank. The scaling used here is an admissible
change of Weierstrass coordinates, not a specialization assertion.
-/

@[expose] public section

namespace RankCertificates.Normalization

open WeierstrassCurve

/-- The genuine rank is invariant under an additive equivalence of point groups. -/
theorem hasExactRank_iff_of_addEquiv {E E' : WeierstrassCurve ℚ}
    (e : E.toAffine.Point ≃+ E'.toAffine.Point) (r : ℕ) :
    HasExactRank E r ↔ HasExactRank E' r := by
  unfold HasExactRank rationalRank
  rw [e.toIntLinearEquiv.rank_eq]

/-- A pure coordinate scaling. -/
def scaleChange (u : ℚˣ) : VariableChange ℚ := ⟨u, 0, 0, 0⟩

theorem scaleChange_model (u : ℚˣ) (a b : ℚ) :
    scaleChange u • model a b = model ((u : ℚ)⁻¹ ^ 2 * a) ((u : ℚ)⁻¹ ^ 4 * b) := by
  ext <;> simp [scaleChange, model, variableChange_def]

/-- Point-group equivalence for a homogeneous scaling of the coefficients. -/
noncomputable def coefficientScaleEquiv (u : ℚˣ) (a b : ℚ)
    [(model a b).IsElliptic] :
    (model ((u : ℚ) ^ 2 * a) ((u : ℚ) ^ 4 * b)).toAffine.Point ≃+
      (model a b).toAffine.Point := by
  have h : scaleChange u⁻¹ • model a b =
      model ((u : ℚ) ^ 2 * a) ((u : ℚ) ^ 4 * b) := by
    rw [scaleChange_model]
    simp
  exact (Affine.Point.equivOfEq h).symm.trans (Affine.Point.equivVariableChange _ _)

/-- Point-group equivalence for a homogeneous scaling of the coefficients. -/
noncomputable def modelCoordinateScaleEquiv (u a b : ℚ) (hu : u ≠ 0)
    [(model a b).IsElliptic] :
    (model (u ^ 2 * a) (u ^ 4 * b)).toAffine.Point ≃+ (model a b).toAffine.Point :=
  coefficientScaleEquiv (Units.mk0 u hu) a b

theorem point_equivOfEq_symm {W W' : WeierstrassCurve ℚ} (h : W = W') :
    (Affine.Point.equivOfEq h).symm = Affine.Point.equivOfEq h.symm := by
  subst h
  rfl

@[simp] theorem coefficientScaleEquiv_zero (u : ℚˣ) (a b : ℚ)
    [(model a b).IsElliptic] : coefficientScaleEquiv u a b 0 = 0 := map_zero _

theorem coefficientScaleEquiv_some (u : ℚˣ) (a b : ℚ)
    [(model a b).IsElliptic] {X Y : ℚ}
    (h : (model ((u : ℚ) ^ 2 * a) ((u : ℚ) ^ 4 * b)).toAffine.Nonsingular X Y)
    (h' : (model a b).toAffine.Nonsingular ((u : ℚ)⁻¹ ^ 2 * X) ((u : ℚ)⁻¹ ^ 3 * Y)) :
    coefficientScaleEquiv u a b (.some X Y h) =
      .some ((u : ℚ)⁻¹ ^ 2 * X) ((u : ℚ)⁻¹ ^ 3 * Y) h' := by
  simp only [coefficientScaleEquiv, AddEquiv.trans_apply, point_equivOfEq_symm,
    Affine.Point.equivOfEq_some, Affine.Point.equivVariableChange_some]
  apply Affine.Point.some_eq_some (model a b)
  · simp [scaleChange]
  · simp [scaleChange]

@[simp] theorem modelCoordinateScaleEquiv_zero (u a b : ℚ) (hu : u ≠ 0)
    [(model a b).IsElliptic] : modelCoordinateScaleEquiv u a b hu 0 = 0 := map_zero _

theorem modelCoordinateScaleEquiv_some (u a b : ℚ) (hu : u ≠ 0)
    [(model a b).IsElliptic] {X Y : ℚ}
    (h : (model (u ^ 2 * a) (u ^ 4 * b)).toAffine.Nonsingular X Y)
    (h' : (model a b).toAffine.Nonsingular (X / u ^ 2) (Y / u ^ 3)) :
    modelCoordinateScaleEquiv u a b hu (.some X Y h) = .some (X / u ^ 2) (Y / u ^ 3) h' := by
  have h'' : (model a b).toAffine.Nonsingular (u⁻¹ ^ 2 * X) (u⁻¹ ^ 3 * Y) := by
    simpa only [inv_pow, div_eq_mul_inv, mul_comm X, mul_comm Y] using h'
  change coefficientScaleEquiv (Units.mk0 u hu) a b (.some X Y h) = _
  calc
    _ = .some (u⁻¹ ^ 2 * X) (u⁻¹ ^ 3 * Y) h'' :=
      coefficientScaleEquiv_some (Units.mk0 u hu) a b h h''
    _ = .some (X / u ^ 2) (Y / u ^ 3) h' := by
      apply Affine.Point.some_eq_some (model a b)
      · rw [div_eq_mul_inv, inv_pow, mul_comm]
      · rw [div_eq_mul_inv, inv_pow, mul_comm]
  rfl

/-- Point-group equivalence for a homogeneous scaling of the coefficients. -/
noncomputable def modelScaleEquiv (s a b : ℚ) (hs : s ≠ 0)
    [(model a b).IsElliptic] :
    (model (s ^ 4 * a) (s ^ 8 * b)).toAffine.Point ≃+ (model a b).toAffine.Point := by
  let u : ℚˣ := Units.mk0 (s⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hs))
  have h : scaleChange u • model a b = model (s ^ 4 * a) (s ^ 8 * b) := by
    rw [scaleChange_model]
    simp [u, inv_pow, ← pow_mul]
  exact (Affine.Point.equivOfEq h).symm.trans (Affine.Point.equivVariableChange _ _)

theorem hasExactRank_model_scale (s a b : ℚ) (hs : s ≠ 0)
    [(model a b).IsElliptic] (r : ℕ) :
    HasExactRank (model (s ^ 4 * a) (s ^ 8 * b)) r ↔ HasExactRank (model a b) r :=
  hasExactRank_iff_of_addEquiv (modelScaleEquiv s a b hs) r



theorem model_scale_isElliptic (s a b : ℚ) (hs : s ≠ 0)
    [(model a b).IsElliptic] : (model (s ^ 4 * a) (s ^ 8 * b)).IsElliptic := by
  let u : ℚˣ := Units.mk0 (s⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hs))
  have h : scaleChange u • model a b = model (s ^ 4 * a) (s ^ 8 * b) := by
    rw [scaleChange_model]
    simp [u, inv_pow, ← pow_mul]
  rw [← h]
  infer_instance

end RankCertificates.Normalization
