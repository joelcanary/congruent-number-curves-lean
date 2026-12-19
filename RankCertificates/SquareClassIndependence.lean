/-
Adapted from `RankCertificates/SquareClassIndependence.lean` of https://github.com/pmaronow/ec567-palomar
(commit b1f2ded85275), by P. M. Aronow, released under the Apache License 2.0.
Changes: removed the declarations specific to the rank-5, 6 and 7 families (squareClass_maskValueFrom_ofFn, squareClass_maskValue_ofFn, mask_classes_linearIndependent, mask_classes_span_card, mask_classes_closure_card, mask_classes_closure_card_of_signedPrimes, mask_family_closure_card_of_signedPrimes, knownclasses5E_closure_card, knownclasses5Ep_closure_card, knownclasses6E_closure_card, knownclasses6Ep_closure_card, knownclasses7E_closure_card, knownclasses7Ep_closure_card) and the imports of DescentWitnesses, MatrixCertificates.
-/
module

public import RankCertificates.SquareClassSign
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Prime squareclasses and binary certificates

Prime valuation parity detects each coordinate in a finite family of distinct
positive primes. The resulting injective linear map transfers binary matrix
independence to genuine rational squareclasses.
-/

@[expose] public section

namespace RankCertificates

-- `Mathlib.GroupTheory.Nilpotent` also derives an additive commutative group
-- structure on `ZMod 2` via simplicity. Use the ring's canonical additive
-- structure so its self-module and function-module instances agree with the
-- linear maps below.
local instance : AddCommGroup (ZMod 2) := (ZMod.commRing 2).toAddCommGroup

/-- Every rational squareclass has exponent dividing two. -/
theorem rationalSquareClasses_pow_two (x : RationalSquareClasses) : x ^ 2 = 1 := by
  refine QuotientGroup.induction_on x fun u => ?_
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

/-- Rational squareclasses form a vector space over the binary field. -/
noncomputable instance rationalSquareClassesModule :
    Module (ZMod 2) (Additive RationalSquareClasses) :=
  AddCommGroup.zmodModule (fun x => by
    change x.toMul ^ 2 = 1
    exact rationalSquareClasses_pow_two x.toMul)

/-- The linear combination of the squareclasses of a finite family of
rational columns. The zero convention for `rationalSquareClass` is inherited;
all arithmetic independence results below require nonzero columns. -/
noncomputable def squareClassLinearMap {n : ℕ} (columns : Fin n → ℚ) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] Additive RationalSquareClasses :=
  Fintype.linearCombination (ZMod 2)
    (fun i => Additive.ofMul (rationalSquareClass (columns i)))

/-- Prime valuation parity recovers one coefficient of a linear combination
of the squareclasses of distinct primes. -/
theorem primeParity_squareClassLinearMap {n : ℕ} (P : Fin n → ℕ)
    (hP : ∀ i, (P i).Prime) (hinj : Function.Injective P)
    (v : Fin n → ZMod 2) (j : Fin n) :
    primeParity (P j) (hP j) (squareClassLinearMap (fun i => (P i : ℚ)) v) = v j := by
  classical
  change (primeParity (P j) (hP j)).toZModLinearMap 2
      (squareClassLinearMap (fun i => (P i : ℚ)) v) = v j
  simp only [squareClassLinearMap, Fintype.linearCombination_apply,
    map_sum, map_smul, AddMonoidHom.coe_toZModLinearMap]
  rw [Finset.sum_eq_single j]
  · rw [primeParity_prime (hP j) (hP j)]
    simp
  · intro i _ hij
    rw [primeParity_prime (hP j) (hP i)]
    simp [show P j ≠ P i from fun h => hij (hinj h).symm]
  · simp

/-- Distinct positive prime squareclasses give an injective binary linear map. -/
theorem prime_squareClassLinearMap_injective {n : ℕ} (P : Fin n → ℕ)
    (hP : ∀ i, (P i).Prime) (hinj : Function.Injective P) :
    Function.Injective (squareClassLinearMap (fun i => (P i : ℚ))) := by
  intro v w h
  funext j
  have := congrArg (primeParity (P j) (hP j)) h
  simpa only [primeParity_squareClassLinearMap P hP hinj] using this

/-- The squareclasses of distinct positive primes are linearly independent
in the actual rational squareclass vector space. -/
theorem prime_squareclasses_linearIndependent {n : ℕ} (P : Fin n → ℕ)
    (hP : ∀ i, (P i).Prime) (hinj : Function.Injective P) :
    LinearIndependent (ZMod 2)
      (fun i => Additive.ofMul (rationalSquareClass (P i : ℚ))) :=
  linearIndependent_iff_injective_fintypeLinearCombination.mpr
    (prime_squareClassLinearMap_injective P hP hinj)

/-- The column list used in descent starts with the negative sign and then
contains positive primes. -/
def signedPrimeColumns {n : ℕ} (P : Fin n → ℕ) : Fin (n + 1) → ℚ :=
  Fin.cons (-1) (fun i => (P i : ℚ))

@[simp] theorem signedPrimeColumns_zero {n : ℕ} (P : Fin n → ℕ) :
    signedPrimeColumns P 0 = -1 := rfl

@[simp] theorem signedPrimeColumns_succ {n : ℕ} (P : Fin n → ℕ) (i : Fin n) :
    signedPrimeColumns P i.succ = (P i : ℚ) := rfl

/-- All signed prime columns are nonzero. -/
theorem signedPrimeColumns_ne_zero {n : ℕ} (P : Fin n → ℕ)
    (hP : ∀ i, (P i).Prime) (i : Fin (n + 1)) : signedPrimeColumns P i ≠ 0 := by
  refine Fin.cases (by norm_num [signedPrimeColumns]) (fun j => ?_) i
  exact Nat.cast_ne_zero.mpr (hP j).ne_zero

/-- Sign recovers the coefficient of the negative column. -/
theorem sign_signedPrimeLinearMap {n : ℕ} (P : Fin n → ℕ)
    (hP : ∀ i, (P i).Prime) (v : Fin (n + 1) → ZMod 2) :
    squareClassSign (squareClassLinearMap (signedPrimeColumns P) v) = v 0 := by
  change squareClassSign.toZModLinearMap 2
    (squareClassLinearMap (signedPrimeColumns P) v) = v 0
  simp only [squareClassLinearMap, Fintype.linearCombination_apply, Fin.sum_univ_succ]
  simp only [map_add, map_sum, map_smul, AddMonoidHom.coe_toZModLinearMap,
    signedPrimeColumns_zero, signedPrimeColumns_succ, squareClassSign_neg_one,
    squareClassSign_prime (hP _), smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, add_zero]

/-- Prime parity recovers each prime coefficient in the signed column map. -/
theorem primeParity_signedPrimeLinearMap {n : ℕ} (P : Fin n → ℕ)
    (hP : ∀ i, (P i).Prime) (hinj : Function.Injective P)
    (v : Fin (n + 1) → ZMod 2) (j : Fin n) :
    primeParity (P j) (hP j) (squareClassLinearMap (signedPrimeColumns P) v) =
      v j.succ := by
  classical
  change (primeParity (P j) (hP j)).toZModLinearMap 2
    (squareClassLinearMap (signedPrimeColumns P) v) = v j.succ
  simp only [squareClassLinearMap, Fintype.linearCombination_apply, Fin.sum_univ_succ]
  simp only [map_add, map_sum, map_smul, AddMonoidHom.coe_toZModLinearMap,
    signedPrimeColumns_zero, signedPrimeColumns_succ, primeParity_neg_one,
    smul_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · rw [primeParity_prime (hP j) (hP j)]
    simp
  · intro i _ hij
    rw [primeParity_prime (hP j) (hP i)]
    simp [show P j ≠ P i from fun h => hij (hinj h).symm]
  · simp

/-- Including the sign column preserves injectivity of distinct-prime
squareclass coordinates. -/
theorem signedPrime_squareClassLinearMap_injective {n : ℕ} (P : Fin n → ℕ)
    (hP : ∀ i, (P i).Prime) (hinj : Function.Injective P) :
    Function.Injective (squareClassLinearMap (signedPrimeColumns P)) := by
  intro v w h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have := congrArg squareClassSign h
    simpa only [sign_signedPrimeLinearMap P hP] using this
  · have := congrArg (primeParity (P j) (hP j)) h
    simpa only [primeParity_signedPrimeLinearMap P hP hinj] using this

/-- The sign and distinct positive prime squareclasses are independent. -/
theorem signedPrime_squareclasses_linearIndependent {n : ℕ} (P : Fin n → ℕ)
    (hP : ∀ i, (P i).Prime) (hinj : Function.Injective P) :
    LinearIndependent (ZMod 2) (fun i => Additive.ofMul
      (rationalSquareClass (signedPrimeColumns P i))) :=
  linearIndependent_iff_injective_fintypeLinearCombination.mpr
    (signedPrime_squareClassLinearMap_injective P hP hinj)

/-- Additive subgroup generation and binary linear span agree in a group
of exponent two. -/
theorem squareClasses_span_toAddSubgroup (s : Set (Additive RationalSquareClasses)) :
    (Submodule.span (ZMod 2) s).toAddSubgroup = AddSubgroup.closure s := by
  apply le_antisymm
  · change Submodule.span (ZMod 2) s ≤
      AddSubgroup.toZModSubmodule 2 (AddSubgroup.closure s)
    exact Submodule.span_le.mpr AddSubgroup.subset_closure
  · exact (AddSubgroup.closure_le _).mpr Submodule.subset_span

/-- Multiplicative subgroup generation of squareclasses is the same binary
span after changing notation from multiplication to addition. -/
theorem squareClasses_closure_toAddSubgroup {ι : Type*}
    (f : ι → RationalSquareClasses) :
    (Subgroup.closure (Set.range f)).toAddSubgroup =
      (Submodule.span (ZMod 2)
        (Set.range (fun i => Additive.ofMul (f i)))).toAddSubgroup := by
  rw [squareClasses_span_toAddSubgroup, Subgroup.toAddSubgroup_closure]
  rfl

/-- A list is an ordered sign column followed by distinct positive primes.
The order is part of the condition, so it agrees with the archived bit masks. -/
def IsSignedPrimeColumnList {n : ℕ} (columns : List ℚ) : Prop :=
  ∃ P : Fin n → ℕ, (∀ i, (P i).Prime) ∧ Function.Injective P ∧
    columns = List.ofFn (signedPrimeColumns P)

/-- Independent actual squareclasses generate a subgroup with the expected
cardinality. -/
theorem squareClasses_closure_card_of_linearIndependent {d : ℕ}
    (f : Fin d → RationalSquareClasses)
    (hli : LinearIndependent (ZMod 2) (fun i => Additive.ofMul (f i))) :
    Nat.card (Subgroup.closure (Set.range f)) = 2 ^ d := by
  classical
  change Nat.card ((Subgroup.closure (Set.range f)).toAddSubgroup) = _
  rw [squareClasses_closure_toAddSubgroup]
  have : Module.Finite (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (fun i => Additive.ofMul (f i)))) :=
    Module.Finite.span_of_finite (ZMod 2) (Set.finite_range _)
  change Nat.card (Submodule.span (ZMod 2)
    (Set.range (fun i => Additive.ofMul (f i)))) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card,
    ZMod.card, finrank_span_eq_card hli, Fintype.card_fin]

end RankCertificates
