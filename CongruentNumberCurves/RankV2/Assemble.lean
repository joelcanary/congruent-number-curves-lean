/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.Checker
public import RankCertificates.AmbientDescent
public import RankCertificates.SquareClassImageFinite
public import RankCertificates.TwoIsogenyRank

/-!
# From a checked certificate to the exact rank

`checkCurve` is a boolean function of the certificate data. `hasExactRank_of_checkCurve` says
that when it returns `true`, the curve `y² = x³ − m² x` has the stated rank. Each step of the
check is turned into a statement about the actual two-isogeny images:

* every row is one of the local conditions proved in `LocalOddCurves` and `Local2`, so it
  vanishes on the image, and the image lies in the kernel of the row matrix;
* every listed point lies on the curve, and the class of its `x`-coordinate is the listed
  product of columns, so these classes lie in the image;
* the kernel of the row matrix equals the span of the listed classes (an exhaustive count),
  which gives the upper and the lower bound at once.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2

open RankCertificates RankCertificates.LocalDescent RankCertificates.LocalValuations

/-! ## Valuations of the curve parameter -/

/-- `p` divides `m` exactly once. -/
def exactlyOnce (m p : ℕ) : Bool := m % p == 0 && (m / p) % p != 0

theorem exactlyOnce_spec {m p : ℕ} (h : exactlyOnce m p = true) :
    m = p * (m / p) ∧ ¬ p ∣ m / p := by
  rw [exactlyOnce, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact ⟨(Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)).symm,
    fun hd => h.2 (Nat.mod_eq_zero_of_dvd hd)⟩

theorem padicValRat_of_exactlyOnce {m p : ℕ} (hp : p.Prime) (h : exactlyOnce m p = true) :
    padicValRat p (m : ℚ) = 1 := by
  obtain ⟨hm, hk⟩ := exactlyOnce_spec h
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : m / p ≠ 0 := fun h0 => hk (h0 ▸ dvd_zero p)
  rw [padicValRat.of_nat, hm, padicValNat.mul hp.ne_zero hk0, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd hk]
  rfl

theorem unitCharacter_prime_self (p : ℕ) [hp : Fact p.Prime] : unitCharacter p (p : ℚ) = 1 := by
  have h := unitCharacterParity_prime_self p
  rw [unitCharacterParity_apply p (by exact_mod_cast hp.out.ne_zero)] at h
  by_contra hne
  simp [quadraticCharacterBit, hne] at h

theorem unitCharacter_of_exactlyOnce {m p : ℕ} [hp : Fact p.Prime] (h : exactlyOnce m p = true) :
    unitCharacter p (m : ℚ) = legendreSym p ((m / p : ℕ) : ℤ) := by
  obtain ⟨hm, hk⟩ := exactlyOnce_spec h
  have hk0 : m / p ≠ 0 := fun h0 => hk (h0 ▸ dvd_zero p)
  have hcast : (m : ℚ) = (p : ℚ) * (((m / p : ℕ) : ℤ) : ℚ) := by
    rw [Int.cast_natCast, ← Nat.cast_mul, ← hm]
  rw [hcast, unitCharacter_mul p (by exact_mod_cast hp.out.ne_zero) (by exact_mod_cast hk0),
    unitCharacter_prime_self, one_mul,
    unitCharacter_int_of_not_dvd p (by exact_mod_cast hk)]

theorem legendre_not_dvd_of_exactlyOnce {m p : ℕ} (h : exactlyOnce m p = true) :
    ¬ (p : ℤ) ∣ ((m / p : ℕ) : ℤ) := by
  have := (exactlyOnce_spec h).2
  exact_mod_cast this

theorem quadraticCharacterBit_quarterSign (p : ℕ) :
    quadraticCharacterBit (quarterSign p) = Binary.scalar (p / 4 % 2 == 1) := by
  unfold quarterSign
  by_cases he : Even (p / 4)
  · have : p / 4 % 2 = 0 := Nat.even_iff.mp he
    simp [he, this, Binary.scalar]
  · have : p / 4 % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    simp [he, this, Binary.scalar]

theorem scalar_xor (a b : Bool) : Binary.scalar (a ^^ b) = Binary.scalar a + Binary.scalar b := by
  cases a <;> cases b <;> decide

theorem legendreSym_sign {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    legendreSym p a = 1 ∨ legendreSym p a = -1 :=
  legendreSym.eq_one_or_neg_one p (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])

theorem quarterSign_sign (p : ℕ) : quarterSign p = 1 ∨ quarterSign p = -1 := by
  unfold quarterSign
  split_ifs <;> simp

theorem padicValRat_two_of_odd {m : ℕ} (hm : m % 2 = 1) : padicValRat 2 (m : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by omega)]
  rfl

theorem res16_natCast_val (m : ℕ) : (res16 (m : ℚ)).val % 8 = m % 8 := by
  have h := res16_intCast (m : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at h
  rw [h, ZMod.val_natCast]
  omega

/-! ## Rows allowed on each curve -/

/-- The rows proved to vanish on the image for `E_m`. -/
def validE (m : ℕ) (P : List ℕ) : Row → Bool
  | .charVal p c => P.contains p && p % 4 == 1 && exactlyOnce m p &&
      c == legendreBit p ((m / p : ℕ) : ℤ)
  | .two => m % 8 == 1 || m % 8 == 7
  | _ => false

/-- The rows proved to vanish on the image for the partner `y² = x³ + 4 m² x`. -/
def validEp (m : ℕ) (P : List ℕ) : Row → Bool
  | .real => 0 < m
  | .parity p => if p == 2 then (m % 8 == 3 || m % 8 == 5 || m % 4 == 2)
      else P.contains p && p % 4 == 3 && exactlyOnce m p
  | .charVal p c => P.contains p && exactlyOnce m p && exactlyOnce (2 * m) p &&
      (if p % 4 == 3 then c == false
        else p % 4 == 1 && c == (legendreBit p ((2 * m / p : ℕ) : ℤ) ^^ (p / 4 % 2 == 1)))
  | .minusOne => m % 2 == 1 || m % 4 == 2
  | .two => m % 4 == 2

theorem prime_of_contains {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {p : ℕ}
    (h : P.contains p = true) : p.Prime :=
  hP p (List.elem_iff.mp h)

theorem validE_sound {m : ℕ} {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {r : Row}
    (hv : validE m P r = true) :
    r.WellFormed ∧ ∀ q ∈ twoIsogenyImage 0 (-(m : ℚ) ^ 2), r.lin (Additive.ofMul q) = 0 := by
  cases r with
  | charVal p c =>
    simp only [validE, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨hc, hp4⟩, h1⟩, hcb⟩ := hv
    have hp := prime_of_contains hP hc
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨⟨hp, hp2⟩, fun q hq => ?_⟩
    simp only [Row.lin]
    rw [dite_eq_left hp]
    have hrow := curveE_odd_row (p := p) (padicValRat_of_exactlyOnce hp h1) hp4 hq
    rwa [unitCharacter_of_exactlyOnce h1, quadraticCharacterBit_legendreSym hp2
      (legendre_not_dvd_of_exactlyOnce h1), ← hcb] at hrow
  | two =>
    simp only [validE, Bool.or_eq_true, beq_iff_eq] at hv
    have hm2 : m % 2 = 1 := by omega
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    refine ⟨trivial, fun q hq => ?_⟩
    exact curveE_two_row hm0 (padicValRat_two_of_odd hm2) (by rw [res16_natCast_val]; exact hv) hq
  | real => simp [validE] at hv
  | parity p => simp [validE] at hv
  | minusOne => simp [validE] at hv

theorem four_sq_eq_sixteen {m : ℕ} (hm : m % 4 = 2) :
    (4 * (m : ℚ) ^ 2) = 16 * ((m / 2 : ℕ) : ℚ) ^ 2 := by
  have : m = 2 * (m / 2) := by omega
  conv_lhs => rw [this]
  push_cast
  ring

theorem validEp_sound {m : ℕ} {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {r : Row}
    (hv : validEp m P r = true) :
    r.WellFormed ∧ ∀ q ∈ twoIsogenyImage 0 (4 * (m : ℚ) ^ 2), r.lin (Additive.ofMul q) = 0 := by
  cases r with
  | real =>
    simp only [validEp, decide_eq_true_eq] at hv
    refine ⟨trivial, fun q hq => ?_⟩
    exact realSignLinear_actualImage le_rfl (by positivity) hq
  | parity p =>
    by_cases hp2 : p = 2
    · subst hp2
      simp only [validEp, beq_self_eq_true, ite_true, Bool.or_eq_true, beq_iff_eq] at hv
      refine ⟨Nat.prime_two, fun q hq => ?_⟩
      simp only [Row.lin]
      rw [dite_eq_left Nat.prime_two]
      rcases hv with (h | h) | h
      · have hm2 : m % 2 = 1 := by omega
        exact curveEp_odd_two_parity_row (by exact_mod_cast (show m ≠ 0 by omega))
          (padicValRat_two_of_odd hm2) (by rw [res16_natCast_val]; omega) hq
      · have hm2 : m % 2 = 1 := by omega
        exact curveEp_odd_two_parity_row (by exact_mod_cast (show m ≠ 0 by omega))
          (padicValRat_two_of_odd hm2) (by rw [res16_natCast_val]; omega) hq
      · rw [four_sq_eq_sixteen h] at hq
        exact curveEp_even_two_parity_row (by exact_mod_cast (show m / 2 ≠ 0 by omega))
          (padicValRat_two_of_odd (by omega)) hq
    · simp only [validEp, beq_iff_eq, hp2, ite_false, Bool.and_eq_true] at hv
      obtain ⟨⟨hc, hp4⟩, h1⟩ := hv
      have hp := prime_of_contains hP hc
      have : Fact p.Prime := ⟨hp⟩
      refine ⟨hp, fun q hq => ?_⟩
      simp only [Row.lin]
      rw [dite_eq_left hp]
      exact curveEp_odd_valuation_row (padicValRat_of_exactlyOnce hp h1) hp4 hq
  | charVal p c =>
    simp only [validEp, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨hc, h1⟩, h2⟩, hcase⟩ := hv
    have hp := prime_of_contains hP hc
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp4 : p % 4 = 3
    · have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
      simp only [hp4, ↓reduceIte, beq_iff_eq] at hcase
      subst hcase
      refine ⟨⟨hp, hp2⟩, fun q hq => ?_⟩
      simp only [Row.lin]
      rw [dite_eq_left hp]
      have hrow := curveEp_odd_character_row (padicValRat_of_exactlyOnce hp h1) hp4 hq
      rwa [quadraticCharacterBit_one] at hrow
    · simp only [hp4, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcase
      obtain ⟨hp1, hcb⟩ := hcase
      have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp1
      refine ⟨⟨hp, hp2⟩, fun q hq => ?_⟩
      simp only [Row.lin]
      rw [dite_eq_left hp]
      have hrow := curveEp_odd_row (padicValRat_of_exactlyOnce hp h1) hp1 hq
      have h2m : (2 * (m : ℚ)) = ((2 * m : ℕ) : ℚ) := by push_cast; ring
      rw [h2m, unitCharacter_of_exactlyOnce h2,
        quadraticCharacterBit_mul (legendreSym_sign (legendre_not_dvd_of_exactlyOnce h2))
          (quarterSign_sign p),
        quadraticCharacterBit_legendreSym hp2 (legendre_not_dvd_of_exactlyOnce h2),
        quadraticCharacterBit_quarterSign, ← scalar_xor, ← hcb] at hrow
      exact hrow
  | minusOne =>
    simp only [validEp, Bool.or_eq_true, beq_iff_eq] at hv
    refine ⟨trivial, fun q hq => ?_⟩
    rcases hv with h | h
    · exact curveEp_odd_two_row (by exact_mod_cast (show m ≠ 0 by omega))
        (padicValRat_two_of_odd h) hq
    · rw [four_sq_eq_sixteen h] at hq
      exact curveEp_even_minusOne_row (by exact_mod_cast (show m / 2 ≠ 0 by omega))
        (padicValRat_two_of_odd (by omega)) hq
  | two =>
    simp only [validEp, beq_iff_eq] at hv
    refine ⟨trivial, fun q hq => ?_⟩
    rw [four_sq_eq_sixteen hv] at hq
    exact curveEp_even_two_row (by exact_mod_cast (show m / 2 ≠ 0 by omega))
      (padicValRat_two_of_odd (by omega)) hq

/-! ## The ambient space -/

theorem mem_of_dvd_prod {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p.Prime)
    (h : p ∣ P.prod) : p ∈ P := by
  induction P with
  | nil =>
    rw [List.prod_nil, Nat.dvd_one] at h
    exact absurd h hp.one_lt.ne'
  | cons q Q ih =>
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hp (hP q (List.mem_cons.mpr (Or.inl rfl)))).mp h1]
      exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hP r (List.mem_cons.mpr (Or.inr hr))) h1))

theorem mem_of_dvd_sq {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {N : ℕ} (hN : N ∣ P.prod ^ 2)
    {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : c = (N : ℤ) ^ 2 ∨ c = -(N : ℤ) ^ 2)
    (h : (p : ℤ) ∣ c) : p ∈ P := by
  have h1 : (p : ℤ) ∣ (N : ℤ) ^ 2 := by
    rcases hc with rfl | rfl
    · exact h
    · exact dvd_neg.mp h
  have h2 : p ∣ N ^ 2 := by exact_mod_cast h1
  exact mem_of_dvd_prod hP hp (hp.dvd_of_dvd_pow ((hp.dvd_of_dvd_pow h2).trans hN))

theorem mem_range_primesOf {P : List ℕ} {p : ℕ} (h : p ∈ P) : p ∈ Set.range (primesOf P) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i, hi⟩, rfl⟩

theorem primesOf_injective {P : List ℕ} (h : P.Nodup) : Function.Injective (primesOf P) :=
  List.nodup_iff_injective_getElem.mp h

theorem primesOf_prime {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) (i : Fin P.length) :
    (primesOf P i).Prime :=
  hP _ (List.getElem_mem _)

/-- The image lies in the kernel of the row matrix. -/
theorem image_card_le {b : ℚ} {bZ : ℤ} (hbZ : (bZ : ℚ) = b) {P : List ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hnd : P.Nodup)
    (hsupp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ bZ → p ∈ P) {rows : List Row}
    (hrows : ∀ r ∈ rows, r.WellFormed ∧
      ∀ q ∈ twoIsogenyImage 0 b, r.lin (Additive.ofMul q) = 0) :
    Nat.card (twoIsogenyImage 0 b) ≤
      Nat.card ↥(Binary.kernelSubmodule (P.length + 1) (rows.map (fun r => r.code P))) := by
  apply twoIsogenyImage_card_le_verifiedCharacterKernel 0 b (signedPrimeColumns (primesOf P))
  · intro q hq
    subst hbZ
    exact integral_twoIsogenyImage_mem_signedPrime_range 0 bZ (primesOf P) (primesOf_prime hP)
      (primesOf_injective hnd) (fun p hp hd => mem_range_primesOf (hsupp p hp hd))
      (by simpa using hq)
  · intro row hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    exact ⟨r.lin, r.characterRow (hrows r hr).1 P hP, (hrows r hr).2⟩

/-! ## Products of columns -/

/-- The product of the columns selected by the bits of `code`. -/
def maskQ : List ℤ → ℕ → ℚ
  | [], _ => 1
  | c :: cs, code => (if code % 2 = 1 then (c : ℚ) else 1) * maskQ cs (code / 2)

theorem maskQ_ne_zero : ∀ (cs : List ℤ), (∀ c ∈ cs, c ≠ 0) → ∀ code, maskQ cs code ≠ 0
  | [], _, _ => one_ne_zero
  | c :: cs, h, code => by
    rw [maskQ]
    refine mul_ne_zero ?_ (maskQ_ne_zero cs (fun d hd => h d (List.mem_cons.mpr (Or.inr hd))) _)
    split_ifs
    · exact_mod_cast h c (List.mem_cons.mpr (Or.inl rfl))
    · exact one_ne_zero

theorem maskQ_class (w : ℕ) (f : Fin w → ℤ) (hf : ∀ i, f i ≠ 0) (code : ℕ) :
    Fintype.linearCombination (ZMod 2) (fun i => Additive.ofMul (rationalSquareClass (f i : ℚ)))
      (Binary.vector w code) =
      Additive.ofMul (rationalSquareClass (maskQ (List.ofFn f) code)) := by
  induction w generalizing code with
  | zero =>
    simp [maskQ, Fintype.linearCombination_apply]
  | succ w ih =>
    have hrest := ih (fun i => f i.succ) (fun i => hf _) (code / 2)
    rw [Fintype.linearCombination_apply] at hrest
    rw [Fintype.linearCombination_apply, Fin.sum_univ_succ, List.ofFn_succ, maskQ]
    have hshift : ∀ i : Fin w, Binary.vector (w + 1) code i.succ = Binary.vector w (code / 2) i := by
      intro i
      simp only [Binary.vector, Fin.val_succ, Nat.testBit_succ]
    simp only [hshift, hrest]
    have hm0 := maskQ_ne_zero (List.ofFn fun i : Fin w => f i.succ)
      (fun d hd => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
        exact hf _) (code / 2)
    have hf0 : (f 0 : ℚ) ≠ 0 := by exact_mod_cast hf 0
    by_cases hc : code % 2 = 1
    · have hv : Binary.vector (w + 1) code 0 = 1 := by
        simp [Binary.vector, Nat.testBit_zero, hc, Binary.scalar]
      rw [hv, one_smul, ite_eq_left hc, rationalSquareClass_mul hf0 hm0, ofMul_mul]
    · have hv : Binary.vector (w + 1) code 0 = 0 := by
        simp [Binary.vector, Nat.testBit_zero, hc, Binary.scalar]
      rw [hv, zero_smul, zero_add, ite_eq_right hc, one_mul]

/-- The column values as a function. -/
def colF (P : List ℕ) : Fin (P.length + 1) → ℤ := Fin.cons (-1) (fun j => ((P[j] : ℕ) : ℤ))

theorem ofFn_colF (P : List ℕ) : List.ofFn (colF P) = columnsZ P := by
  rw [List.ofFn_succ]
  simp only [colF, Fin.cons_zero, Fin.cons_succ, columnsZ]
  congr 1
  exact List.ofFn_getElem_eq_map P (fun p : ℕ => (p : ℤ))

theorem signedPrimeColumns_colF (P : List ℕ) :
    signedPrimeColumns (primesOf P) = fun i => (colF P i : ℚ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [colF]
  · simp [colF, primesOf]

theorem squareClassLinearMap_vector (P : List ℕ) (hP : ∀ p ∈ P, p.Prime) (code : ℕ) :
    squareClassLinearMap (signedPrimeColumns (primesOf P)) (Binary.vector (P.length + 1) code) =
      Additive.ofMul (rationalSquareClass (maskQ (columnsZ P) code)) := by
  rw [← ofFn_colF, ← maskQ_class]
  · rw [signedPrimeColumns_colF]
    rfl
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [colF]
    · simp only [colF, Fin.cons_succ]
      exact_mod_cast (hP _ (List.getElem_mem _)).ne_zero

theorem columnsZ_ne_zero {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) : ∀ c ∈ columnsZ P, c ≠ 0 := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · norm_num
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact_mod_cast (hP p hp).ne_zero

/-! ## Known classes in the image

The points are given with integer coordinates, `x = X / Z²` and `y = Y / Z³`, so that the kernel
checks them with integer arithmetic only (rational arithmetic in the kernel is far more costly). -/

/-- The product of the columns selected by the bits of `code`, in `ℤ`. -/
def maskZ : List ℤ → ℕ → ℤ
  | [], _ => 1
  | c :: cs, code => (if code % 2 = 1 then c else 1) * maskZ cs (code / 2)

theorem maskZ_cast : ∀ (cs : List ℤ) (code : ℕ), ((maskZ cs code : ℤ) : ℚ) = maskQ cs code
  | [], _ => by simp [maskZ, maskQ]
  | c :: cs, code => by
    rw [maskZ, maskQ, Int.cast_mul, maskZ_cast cs]
    split_ifs <;> simp

/-- A point `(X / Z², Y / Z³)`, with the class of `X` (of `b` when `X = 0`) written as the
product of the columns in `code` times `S²`. -/
structure Gen where
  X : ℤ
  Y : ℤ
  Z : ℤ
  S : ℤ
  code : ℕ

/-- The point is on `y² = x³ + b x` and the class of its coordinate is as stated. -/
def Gen.check (b : ℤ) (cols : List ℤ) (g : Gen) : Bool :=
  g.Y * g.Y == g.X * g.X * g.X + b * g.X * (g.Z * g.Z * g.Z * g.Z) && g.Z != 0 && g.S != 0 &&
    (if g.X = 0 then b else g.X) == maskZ cols g.code * (g.S * g.S)

theorem Gen.mem_image {b : ℚ} [(twoTorsionModel 0 b).IsElliptic] {bZ : ℤ} (hbZ : (bZ : ℚ) = b)
    {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {g : Gen} (hg : g.check bZ (columnsZ P) = true) :
    rationalSquareClass (maskQ (columnsZ P) g.code) ∈ twoIsogenyImage 0 b := by
  simp only [Gen.check, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hg
  obtain ⟨⟨⟨hcurve, hZ⟩, hS⟩, hclass⟩ := hg
  have hZq : (g.Z : ℚ) ≠ 0 := by exact_mod_cast hZ
  have hSq : (g.S : ℚ) ≠ 0 := by exact_mod_cast hS
  have hcq : (g.Y : ℚ) * g.Y = g.X * g.X * g.X + b * g.X * (g.Z * g.Z * g.Z * g.Z) := by
    rw [← hbZ]
    exact_mod_cast hcurve
  have hΔ : (model 0 b).Δ ≠ 0 := (twoTorsionModel 0 b).isUnit_Δ.ne_zero
  have hon : OnCurve 0 b ((g.X : ℚ) / g.Z ^ 2) ((g.Y : ℚ) / g.Z ^ 3) := by
    unfold OnCurve
    have key : ((g.Y : ℚ) / g.Z ^ 3) ^ 2 - (((g.X : ℚ) / g.Z ^ 2) ^ 3 + 0 * ((g.X : ℚ) / g.Z ^ 2) ^ 2
        + b * ((g.X : ℚ) / g.Z ^ 2)) =
        ((g.Y : ℚ) * g.Y - (g.X * g.X * g.X + b * g.X * (g.Z * g.Z * g.Z * g.Z))) / g.Z ^ 6 := by
      field_simp
      ring
    rw [hcq, sub_self, zero_div] at key
    exact sub_eq_zero.mp key
  have hmask0 := maskQ_ne_zero _ (columnsZ_ne_zero hP) g.code
  have hns : (twoTorsionModel 0 b).toAffine.Nonsingular ((g.X : ℚ) / g.Z ^ 2) ((g.Y : ℚ) / g.Z ^ 3) := by
    simpa only [twoTorsionModel, model] using onCurve_nonsingular hΔ hon
  refine ⟨.some _ _ hns, ?_⟩
  change (if (g.X : ℚ) / g.Z ^ 2 = 0 then rationalSquareClass b
    else rationalSquareClass ((g.X : ℚ) / g.Z ^ 2)) = _
  by_cases hx : g.X = 0
  · rw [ite_eq_left (by simp [hx]), ← hbZ]
    rw [if_pos hx] at hclass
    have : (bZ : ℚ) = maskQ (columnsZ P) g.code * (g.S : ℚ) ^ 2 := by
      rw [← maskZ_cast, pow_two]
      exact_mod_cast hclass
    rw [this, rationalSquareClass_mul_square hmask0 hSq]
  · have hxq : (g.X : ℚ) ≠ 0 := by exact_mod_cast hx
    rw [ite_eq_right (div_ne_zero hxq (pow_ne_zero 2 hZq))]
    rw [if_neg hx] at hclass
    have : (g.X : ℚ) / g.Z ^ 2 = maskQ (columnsZ P) g.code * ((g.S : ℚ) / g.Z) ^ 2 := by
      rw [← maskZ_cast, div_pow, mul_div_assoc', pow_two (g.S : ℚ)]
      congr 1
      exact_mod_cast hclass
    rw [this, rationalSquareClass_mul_square hmask0 (div_ne_zero hSq hZq)]

/-- Exact size of the image from a certificate on one side. -/
theorem image_card {b : ℚ} [(twoTorsionModel 0 b).IsElliptic] {bZ : ℤ} (hbZ : (bZ : ℚ) = b)
    {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) (hnd : P.Nodup)
    (hsupp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ bZ → p ∈ P) {rows : List Row}
    (hrows : ∀ r ∈ rows, r.WellFormed ∧
      ∀ q ∈ twoIsogenyImage 0 b, r.lin (Additive.ofMul q) = 0)
    {gens : List Gen} (hgens : ∀ g ∈ gens, g.check bZ (columnsZ P) = true)
    (cert : Binary.kernelCodes (P.length + 1) (rows.map (fun r => r.code P)) =
      Binary.sortCodes (Binary.spanCodes (gens.map Gen.code)))
    (bounds : ∀ c ∈ gens.map Gen.code, c < 2 ^ (P.length + 1)) :
    Nat.card (twoIsogenyImage 0 b) = 2 ^ gens.length := by
  apply le_antisymm
  · refine (image_card_le hbZ hP hnd hsupp hrows).trans (le_of_eq ?_)
    rw [Nat.card_eq_fintype_card, Binary.kernelSubmodule_card (size := 2 ^ gens.length)
      (by rw [cert, Binary.length_sortCodes, Binary.length_spanCodes, List.length_map])]
  · have hb0 : b ≠ 0 := twoTorsion_b_ne_zero 0 b
    let f : Fin gens.length → RationalSquareClasses :=
      fun j => rationalSquareClass (maskQ (columnsZ P) gens[j].code)
    apply twoIsogenyImage_card_lowerBound_of_closure 0 b (Set.range f) gens.length
    · apply squareClasses_closure_card_of_linearIndependent f
      have e : gens.length = (gens.map Gen.code).length := (List.length_map _).symm
      have hli := ((Binary.generators_linearIndependent cert bounds).comp (Fin.cast e)
        (Fin.cast_injective e)).map' (squareClassLinearMap (signedPrimeColumns (primesOf P)))
        (LinearMap.ker_eq_bot.mpr (signedPrime_squareClassLinearMap_injective (primesOf P)
          (primesOf_prime hP) (primesOf_injective hnd)))
      convert hli using 1
      funext j
      simp only [Function.comp_apply, Binary.generatorFamily, f]
      rw [squareClassLinearMap_vector P hP]
      simp [Fin.getElem_fin]
    · intro q hq
      rw [twoIsogenyImage_eq_subgroup 0 b hb0]
      refine (Subgroup.closure_le _).mpr ?_ hq
      rintro _ ⟨j, rfl⟩
      have h := Gen.mem_image (g := gens[j]) hbZ hP (hgens _ (List.getElem_mem j.isLt))
      rwa [twoIsogenyImage_eq_subgroup 0 b hb0] at h

/-! ## The check for one curve -/

/-- The certificate of one side: primes, rows and known classes. -/
def checkSide (bZ : ℤ) (N : ℕ) (P : List ℕ) (valid : Row → Bool) (rows : List Row)
    (gens : List Gen) : Bool :=
  P.all isPrimeB && decide P.Nodup && P.prod ^ 2 % N == 0 && rows.all valid &&
    gens.all (Gen.check bZ (columnsZ P)) &&
    Binary.kernelCodes (P.length + 1) (rows.map (fun r => r.code P)) ==
      Binary.sortCodes (Binary.spanCodes (gens.map Gen.code)) &&
    (gens.map Gen.code).all (fun c => decide (c < 2 ^ (P.length + 1)))

theorem image_card_of_checkSide {b : ℚ} [(twoTorsionModel 0 b).IsElliptic] {N : ℕ} {bZ : ℤ}
    (hbZ : (bZ : ℚ) = b) (hN : bZ = (N : ℤ) ^ 2 ∨ bZ = -(N : ℤ) ^ 2)
    {P : List ℕ} {valid : Row → Bool}
    (hvalid : (∀ p ∈ P, p.Prime) → ∀ r, valid r = true → r.WellFormed ∧
      ∀ q ∈ twoIsogenyImage 0 b, r.lin (Additive.ofMul q) = 0)
    {rows : List Row} {gens : List Gen} (h : checkSide bZ N P valid rows gens = true) :
    Nat.card (twoIsogenyImage 0 b) = 2 ^ gens.length := by
  simp only [checkSide, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hprime, hnd⟩, hdvd⟩, hrows⟩, hgens⟩, hcert⟩, hbounds⟩ := h
  have hP : ∀ p ∈ P, p.Prime := fun p hp => prime_of_isPrimeB (hprime p hp)
  exact image_card hbZ hP hnd
    (fun p hp hd => mem_of_dvd_sq hP (Nat.dvd_of_mod_eq_zero hdvd) hp hN hd)
    (fun r hr => hvalid hP r (hrows r hr)) hgens hcert hbounds

/-- The whole certificate for `E_m : y² = x³ − m² x` and rank `r`. -/
def checkCurve (m : ℕ) (P Q : List ℕ) (rowsE rowsEp : List Row) (gensE gensEp : List Gen)
    (r : ℕ) : Bool :=
  0 < m && r + 2 == gensE.length + gensEp.length &&
    checkSide (-((m * m : ℕ) : ℤ)) m P (validE m P) rowsE gensE &&
    checkSide ((4 * m * m : ℕ) : ℤ) (2 * m) Q (validEp m Q) rowsEp gensEp

/-- A checked certificate gives the exact rank. -/
theorem hasExactRank_of_checkCurve {m : ℕ} {P Q : List ℕ} {rowsE rowsEp : List Row}
    {gensE gensEp : List Gen} {r : ℕ}
    (h : checkCurve m P Q rowsE rowsEp gensE gensEp r = true) :
    HasExactRank (twoTorsionModel 0 (-(m : ℚ) ^ 2)) r := by
  simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hm, hr⟩, hE⟩, hEp⟩ := h
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have : (twoTorsionModel 0 (-(m : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by simpa using hm0) (by
      have : (0 : ℚ) ^ 2 - 4 * -(m : ℚ) ^ 2 = 4 * (m : ℚ) ^ 2 := by ring
      rw [this]
      positivity)
  have : (twoTorsionModel 0 (4 * (m : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by positivity) (by
      have : (0 : ℚ) ^ 2 - 4 * (4 * (m : ℚ) ^ 2) = -(16 * (m : ℚ) ^ 2) := by ring
      rw [this, neg_ne_zero]
      positivity)
  have cE := image_card_of_checkSide (bZ := -((m * m : ℕ) : ℤ)) (by push_cast; ring)
    (Or.inr (by push_cast; ring))
    (fun hP r hv => validE_sound hP hv) hE
  have cEp := image_card_of_checkSide (bZ := ((4 * m * m : ℕ) : ℤ)) (by push_cast; ring)
    (Or.inl (by push_cast; ring)) (fun hP r hv => validEp_sound hP hv) hEp
  refine hasExactRank_of_twoIsogeny_image_cardinalities 0 (-(m : ℚ) ^ 2) r
    gensE.length gensEp.length ⟨cE, ?_⟩ hr
  have h1 : (-2 * (0 : ℚ)) = 0 := by ring
  have h2 : ((0 : ℚ) ^ 2 - 4 * -(m : ℚ) ^ 2) = 4 * (m : ℚ) ^ 2 := by ring
  rw [h1, h2]
  exact cEp

end CongruentNumberCurves.RankV2
