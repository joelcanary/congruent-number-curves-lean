/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import RankCertificates.LocalCharacterRows
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Residues modulo `16` and the two characters at `2`

A rational number with odd denominator lies in `ℤ_[2]`, so it has a residue modulo `16`
(`res16`), and this residue is additive and multiplicative on such numbers. The odd part
`x / 2^{v_2(x)}` of a nonzero rational has an odd residue, and two characters of it are
well defined on rational square classes:

* `minusOneLinear`: `0` when the odd part is `1 (mod 4)`, `1` otherwise;
* `twoLinear`: `0` when the odd part is `±1 (mod 8)`, `1` otherwise.

Every finite statement about residues is checked by `decide` on `ZMod 16`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2

open RankCertificates RankCertificates.LocalValuations

/-- Rationals with odd denominator, the rationals inside `ℤ_[2]`. -/
def Int2 (q : ℚ) : Prop := ¬ 2 ∣ q.den

theorem int2_intCast (z : ℤ) : Int2 (z : ℚ) := by
  simp [Int2]

theorem Int2.mul {q r : ℚ} (hq : Int2 q) (hr : Int2 r) : Int2 (q * r) := fun h =>
  ((Nat.Prime.dvd_mul Nat.prime_two).mp (h.trans (Rat.mul_den_dvd q r))).elim hq hr

theorem Int2.add {q r : ℚ} (hq : Int2 q) (hr : Int2 r) : Int2 (q + r) := fun h =>
  ((Nat.Prime.dvd_mul Nat.prime_two).mp (h.trans (Rat.add_den_dvd q r))).elim hq hr

theorem Int2.neg {q : ℚ} (hq : Int2 q) : Int2 (-q) := by
  simpa [Int2, Rat.neg_den] using hq

theorem Int2.sub {q r : ℚ} (hq : Int2 q) (hr : Int2 r) : Int2 (q - r) := by
  rw [sub_eq_add_neg]
  exact hq.add hr.neg

theorem Int2.pow {q : ℚ} (hq : Int2 q) (k : ℕ) : Int2 (q ^ k) := by
  induction k with
  | zero => simpa using int2_intCast 1
  | succ k ih => rw [pow_succ]; exact ih.mul hq

theorem int2_of_valuation_nonneg {q : ℚ} (h : 0 ≤ padicValRat 2 q) : Int2 q := by
  intro hd
  exact denominator_unit_of_nonnegative_valuation 2 q h ((ZMod.natCast_eq_zero_iff _ _).mpr hd)

/-- The element of `ℤ_[2]` given by a rational with odd denominator. -/
noncomputable def toZ2 {q : ℚ} (h : Int2 q) : ℤ_[2] := ⟨(q : ℚ_[2]), Padic.norm_rat_le_one h⟩

open Classical in
/-- The residue modulo `16` of a rational with odd denominator (`0` otherwise). -/
noncomputable def res16 (q : ℚ) : ZMod (2 ^ 4) :=
  if h : Int2 q then PadicInt.toZModPow 4 (toZ2 h) else 0

theorem res16_eq {q : ℚ} (h : Int2 q) : res16 q = PadicInt.toZModPow 4 (toZ2 h) := by
  rw [res16, dite_eq_left h]

theorem res16_mul {q r : ℚ} (hq : Int2 q) (hr : Int2 r) :
    res16 (q * r) = res16 q * res16 r := by
  rw [res16_eq (hq.mul hr), res16_eq hq, res16_eq hr, ← map_mul]
  congr 1

theorem res16_add {q r : ℚ} (hq : Int2 q) (hr : Int2 r) :
    res16 (q + r) = res16 q + res16 r := by
  rw [res16_eq (hq.add hr), res16_eq hq, res16_eq hr, ← map_add]
  congr 1

theorem res16_intCast (z : ℤ) : res16 (z : ℚ) = (z : ZMod (2 ^ 4)) := by
  rw [res16_eq (int2_intCast z)]
  have : toZ2 (int2_intCast z) = (z : ℤ_[2]) := by
    ext
    simp [toZ2]
  rw [this, map_intCast]

theorem res16_neg {q : ℚ} (hq : Int2 q) : res16 (-q) = -res16 q := by
  have h := res16_mul (int2_intCast (-1)) hq
  rw [show ((-1 : ℤ) : ℚ) * q = -q by push_cast; ring, res16_intCast] at h
  rw [h]
  push_cast
  ring

theorem res16_sub {q r : ℚ} (hq : Int2 q) (hr : Int2 r) :
    res16 (q - r) = res16 q - res16 r := by
  rw [sub_eq_add_neg, res16_add hq hr.neg, res16_neg hr, ← sub_eq_add_neg]

theorem res16_pow {q : ℚ} (hq : Int2 q) (k : ℕ) : res16 (q ^ k) = res16 q ^ k := by
  induction k with
  | zero => simpa using res16_intCast 1
  | succ k ih => rw [pow_succ q k, res16_mul (hq.pow k) hq, ih, pow_succ (res16 q) k]

/-- The odd residues modulo `16`. -/
def Odd16 (a : ZMod (2 ^ 4)) : Prop := a.val % 2 = 1

instance (a : ZMod (2 ^ 4)) : Decidable (Odd16 a) := by
  unfold Odd16
  infer_instance

theorem odd16_of_mul_eq_one {a b : ZMod (2 ^ 4)} (h : a * b = 1) : Odd16 a := by
  revert a b
  decide

/-- A rational of `2`-adic valuation zero has an odd residue. -/
theorem res16_odd_of_valuation_zero {q : ℚ} (hq : q ≠ 0) (h : padicValRat 2 q = 0) :
    Odd16 (res16 q) := by
  have h1 : Int2 q := int2_of_valuation_nonneg h.ge
  have h2 : Int2 q⁻¹ := int2_of_valuation_nonneg (by rw [padicValRat.inv, h]; rfl)
  apply odd16_of_mul_eq_one (b := res16 q⁻¹)
  rw [← res16_mul h1 h2, mul_inv_cancel₀ hq]
  simpa using res16_intCast 1

/-- The residue of the odd part `x / 2^{v_2(x)}`. -/
noncomputable def oddResidue (x : ℚ) : ZMod (2 ^ 4) := res16 (normalizedUnit 2 x)

theorem oddResidue_odd {x : ℚ} (hx : x ≠ 0) : Odd16 (oddResidue x) :=
  res16_odd_of_valuation_zero (normalizedUnit_ne_zero 2 hx) (normalizedUnit_valuation_zero 2 hx)

theorem oddResidue_mul {x z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    oddResidue (x * z) = oddResidue x * oddResidue z := by
  rw [oddResidue, normalizedUnit_mul 2 hx hz,
    res16_mul (int2_of_valuation_nonneg (normalizedUnit_valuation_zero 2 hx).ge)
      (int2_of_valuation_nonneg (normalizedUnit_valuation_zero 2 hz).ge)]
  rfl

/-- A bit function on residues that is additive on odd residues and kills odd squares. -/
structure ResidueBit (β : ZMod (2 ^ 4) → ZMod 2) : Prop where
  map_mul : ∀ a b : ZMod (2 ^ 4), Odd16 a → Odd16 b → β (a * b) = β a + β b
  map_sq : ∀ a : ZMod (2 ^ 4), Odd16 a → β (a * a) = 0

/-- The character `[odd part ≢ 1 (mod 4)]`. -/
def minusOneBit (a : ZMod (2 ^ 4)) : ZMod 2 := if a.val % 4 = 1 then 0 else 1

/-- The character `[odd part ≢ ±1 (mod 8)]`. -/
def twoBit (a : ZMod (2 ^ 4)) : ZMod 2 := if a.val % 8 = 1 ∨ a.val % 8 = 7 then 0 else 1

theorem minusOneBit_residueBit : ResidueBit minusOneBit := by
  constructor <;> decide

theorem twoBit_residueBit : ResidueBit twoBit := by
  constructor <;> decide

section Character

variable {β : ZMod (2 ^ 4) → ZMod 2} (hβ : ResidueBit β)

/-- The bit on nonzero rationals, as a homomorphism. -/
noncomputable def rationalResidueBit : ℚˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (β (oddResidue (u : ℚ)))
  map_one' := by
    change β (oddResidue 1) = 0
    have h := hβ.map_sq (oddResidue 1) (oddResidue_odd one_ne_zero)
    rwa [← oddResidue_mul one_ne_zero one_ne_zero, one_mul] at h
  map_mul' u v := by
    change β (oddResidue ((u : ℚ) * (v : ℚ))) = β (oddResidue (u : ℚ)) + β (oddResidue (v : ℚ))
    rw [oddResidue_mul u.ne_zero v.ne_zero]
    exact hβ.map_mul _ _ (oddResidue_odd u.ne_zero) (oddResidue_odd v.ne_zero)

theorem squares_le_rationalResidueBit_ker :
    (powMonoidHom (α := ℚˣ) 2).range ≤ (rationalResidueBit hβ).ker := by
  rintro u ⟨v, rfl⟩
  change β (oddResidue ((v : ℚ) ^ 2)) = 0
  rw [pow_two, oddResidue_mul v.ne_zero v.ne_zero]
  exact hβ.map_sq _ (oddResidue_odd v.ne_zero)

/-- The bit on rational square classes, as a linear functional over `ZMod 2`. -/
noncomputable def residueBitLinear : Additive RationalSquareClasses →ₗ[ZMod 2] ZMod 2 :=
  (QuotientGroup.lift _ (rationalResidueBit hβ)
    (squares_le_rationalResidueBit_ker hβ)).toAdditiveLeft.toZModLinearMap 2

theorem residueBitLinear_apply {x : ℚ} (hx : x ≠ 0) :
    residueBitLinear hβ (Additive.ofMul (rationalSquareClass x)) = β (oddResidue x) := by
  rw [rationalSquareClass, dite_eq_right hx]
  rfl

end Character

/-- `[odd part ≢ 1 (mod 4)]` on rational square classes. -/
noncomputable abbrev minusOneLinear := residueBitLinear minusOneBit_residueBit

/-- `[odd part ≢ ±1 (mod 8)]` on rational square classes. -/
noncomputable abbrev twoLinear := residueBitLinear twoBit_residueBit

end CongruentNumberCurves.RankV2
