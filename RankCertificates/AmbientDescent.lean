/-
Adapted from `RankCertificates/AmbientDescent.lean` of https://github.com/pmaronow/ec567-palomar
(commit b1f2ded85275), by P. M. Aronow, released under the Apache License 2.0.
Changes: removed the declarations specific to the rank-5, 6 and 7 families (actualImageE_mem_signedPrime_range, actualImageE_card_ambient_upperBound, actualImageEp_mem_signedPrime_range, actualImageEp_card_ambient_upperBound, actualImageE_mem_signedPrime_range, actualImageE_card_ambient_upperBound, actualImageEp_mem_signedPrime_range, actualImageEp_card_ambient_upperBound, actualImageE_mem_signedPrime_range, actualImageE_card_ambient_upperBound, actualImageEp_mem_signedPrime_range, actualImageEp_card_ambient_upperBound) and the imports of PrimeCoefficientSupport.
-/
module

public import RankCertificates.SquareClassClassification
public import RankCertificates.LocalCharacterRows

@[expose] public section

/-! Global prime support places every genuine Kummer image of a concrete
prime specialization inside its finite signed-prime ambient space. -/

namespace RankCertificates

/-- Once actual classes satisfy verified local rows, their number is bounded
by the genuine kernel of that binary matrix. The ambient expansion supplies
the rational-point-to-vector bridge. -/
theorem twoIsogenyImage_card_le_binaryKernel {n : ℕ} (a b : ℚ)
    (columns : Fin n → ℚ) (rows : List ℕ)
    (hambient : ∀ q ∈ twoIsogenyImage a b,
      Additive.ofMul q ∈ (squareClassLinearMap columns).range)
    (hrows : ∀ v : Fin n → ZMod 2,
      (squareClassLinearMap columns v).toMul ∈ twoIsogenyImage a b →
      Binary.VectorKernel n rows v) :
    Nat.card (twoIsogenyImage a b) ≤ Nat.card ↥(Binary.kernelSubmodule n rows) := by
  classical
  let repr (q : twoIsogenyImage a b) : Fin n → ZMod 2 :=
    Classical.choose (hambient q.val q.property)
  have hrepr (q : twoIsogenyImage a b) :
      squareClassLinearMap columns (repr q) = Additive.ofMul q.val :=
    Classical.choose_spec (hambient q.val q.property)
  let embed : twoIsogenyImage a b → Binary.kernelSubmodule n rows := fun q =>
    ⟨repr q, hrows (repr q) (by rw [hrepr]; exact q.property)⟩
  apply Nat.card_le_card_of_injective embed
  intro q r h
  have hv : repr q = repr r := congrArg Subtype.val h
  apply Subtype.ext
  have hclass : Additive.ofMul q.val = Additive.ofMul r.val := by
    rw [← hrepr, ← hrepr, hv]
  exact congrArg Additive.toMul hclass

/-- A matrix whose literal rows are verified actual local characters bounds
the full rational-point image by its kernel cardinality. -/
theorem twoIsogenyImage_card_le_verifiedCharacterKernel {n : ℕ} (a b : ℚ)
    (columns : Fin n → ℚ) (rows : List ℕ)
    (hambient : ∀ q ∈ twoIsogenyImage a b,
      Additive.ofMul q ∈ (squareClassLinearMap columns).range)
    (hcharacters : ∀ row ∈ rows,
      ∃ f : Additive RationalSquareClasses →ₗ[ZMod 2] ZMod 2,
        squareClassCharacterRow f columns = Binary.vector n row ∧
        ∀ q ∈ twoIsogenyImage a b, f (Additive.ofMul q) = 0) :
    Nat.card (twoIsogenyImage a b) ≤ Nat.card ↥(Binary.kernelSubmodule n rows) := by
  apply twoIsogenyImage_card_le_binaryKernel a b columns rows hambient
  intro v hv row hrow
  obtain ⟨f, hf, hzero⟩ := hcharacters row hrow
  rw [← hf, ← characterLinear_squareClassLinearMap]
  exact hzero _ hv

end RankCertificates
