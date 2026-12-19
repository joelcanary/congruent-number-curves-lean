/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.Local2
public import CongruentNumberCurves.RankV2.LocalOddCurves

/-!
# Executable pieces of the rank certificates

A rank certificate for `E_m` lists, for the curve and for its partner, the rows of a binary
matrix (each row names a local functional) and the known classes in the image. This file
defines the computable side: primality by trial division, the quadratic character by
Euler's criterion, the binary codes of the rows, and proves that each computed entry is the
value of the functional it names.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2

open RankCertificates RankCertificates.LocalDescent RankCertificates.LocalValuations

/-! ## Bits -/

/-- The number with the given binary digits, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

theorem testBit_ofBits (l : List Bool) (i : ℕ) : (ofBits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [ofBits]
  | cons b bs ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases b <;> simp [ofBits]
    | succ i =>
      rw [Nat.testBit_succ, List.getD_cons_succ, ← ih]
      congr 1
      cases b <;> simp [ofBits]
      omega

/-! ## Primality by trial division -/

/-- No divisor `d` of `p` with `d² ≤ p`, testing `d, d + 1, …` for `fuel` steps. -/
def noSmallDivisor (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 => if p < d * d then true else (p % d != 0) && noSmallDivisor p (d + 1) fuel

theorem noSmallDivisor_spec (p : ℕ) :
    ∀ fuel d, noSmallDivisor p d fuel = true → p < d + fuel →
      ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hlt k hk hkk _
    have : k ≤ k * k := Nat.le_mul_self k
    omega
  | succ fuel ih =>
    intro d h hlt k hk hkk hdvd
    simp only [noSmallDivisor] at h
    split_ifs at h with hpd
    · have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · rw [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hk with rfl | hk'
      · exact h.1 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
      · exact ih (d + 1) h.2 (by omega) k hk' hkk hdvd

/-- Primality by trial division up to the square root. -/
def isPrimeB (p : ℕ) : Bool := 2 ≤ p && noSmallDivisor p 2 p

theorem prime_of_isPrimeB {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  rw [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hp
  have hspec := noSmallDivisor_spec p p 2 h.2 (by omega)
  have hmin := Nat.minFac_sq_le_self (by omega) hp
  have h2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  exact hspec p.minFac h2 (by rw [← pow_two]; exact hmin) (Nat.minFac_dvd p)

/-! ## The quadratic character by Euler's criterion -/

/-- `1` when `a` is not a square modulo the odd prime `p` (for `p ∤ a`). -/
def legendreBit (p : ℕ) (a : ℤ) : Bool := ((a % p).toNat ^ (p / 2)) % p != 1

theorem quadraticCharacterBit_legendreSym {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    quadraticCharacterBit (legendreSym p a) = Binary.scalar (legendreBit p a) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hcast : ((((a % p).toNat ^ (p / 2) : ℕ)) : ZMod p) = (legendreSym p a : ZMod p) := by
    rw [legendreSym.eq_pow, Nat.cast_pow, ← ZMod.intCast_mod a p]
    congr 1
    have h0 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (by exact_mod_cast hp.out.ne_zero)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have hone : ∀ n : ℕ, ((n : ZMod p) = 1 ↔ n % p = 1) := by
    intro n
    constructor
    · intro h
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast, ZMod.val_one] at this
    · intro h
      rw [← ZMod.natCast_mod, h, Nat.cast_one]
  have hne : (-1 : ZMod p) ≠ 1 := by
    have : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
    exact ZMod.neg_one_ne_one
  rcases legendreSym.eq_one_or_neg_one p (by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]) with h | h
  · have hb : legendreBit p a = false := by
      rw [legendreBit, bne_eq_false_iff_eq, ← hone, hcast, h]
      simp
    rw [h, hb]
    rfl
  · have hb : legendreBit p a = true := by
      rw [legendreBit, bne_iff_ne, ne_eq, ← hone, hcast, h]
      push_cast
      exact hne
    rw [h, hb]
    rfl

/-! ## Rows -/

/-- A row of a certificate matrix: the name of a local functional on square classes. -/
inductive Row
  | real
  | parity (p : ℕ)
  | charVal (p : ℕ) (c : Bool)
  | minusOne
  | two
  deriving DecidableEq

/-- The computed value of a row on a column, which is `-1` or a prime. -/
def Row.entry : Row → ℤ → Bool
  | .real, c => decide (c < 0)
  | .parity p, c => c == (p : ℤ)
  | .charVal p b, c => if c == (p : ℤ) then b else legendreBit p c
  | .minusOne, c => if c == -1 then true else if c == 2 then false else c % 4 == 3
  | .two, c => if c == -1 || c == 2 then false else (c % 8 == 3 || c % 8 == 5)

/-- The functional a row names. -/
noncomputable def Row.lin : Row → (Additive RationalSquareClasses →ₗ[ZMod 2] ZMod 2)
  | .real => realSignLinear
  | .parity p => if h : p.Prime then @valuationParityLinear p ⟨h⟩ else 0
  | .charVal p b => if h : p.Prime then @characterValuationLinear p ⟨h⟩ (Binary.scalar b) else 0
  | .minusOne => minusOneLinear
  | .two => twoLinear

/-- The rows whose entries are proved correct. -/
def Row.WellFormed : Row → Prop
  | .parity p => p.Prime
  | .charVal p _ => p.Prime ∧ p ≠ 2
  | _ => True

/-- A column of the ambient space: the sign or a prime. -/
def IsColumn (c : ℤ) : Prop := c = -1 ∨ ∃ q : ℕ, q.Prime ∧ c = q

theorem IsColumn.ne_zero {c : ℤ} (hc : IsColumn c) : (c : ℚ) ≠ 0 := by
  rcases hc with rfl | ⟨q, hq, rfl⟩
  · norm_num
  · exact_mod_cast hq.ne_zero

theorem padicValRat_column {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : IsColumn c) :
    padicValRat p (c : ℚ) = if c = p then 1 else 0 := by
  rcases hc with rfl | ⟨q, hq, rfl⟩
  · have : ((-1 : ℤ) : ℚ) = -1 := by norm_num
    rw [this, padicValRat.neg, padicValRat.one, if_neg]
    have := hp.two_le
    omega
  · have hcast : ((q : ℤ) : ℚ) = (q : ℚ) := by norm_cast
    rw [hcast, padicValRat.of_nat]
    by_cases hqp : q = p
    · subst hqp
      have : Fact q.Prime := ⟨hp⟩
      rw [if_pos rfl, padicValNat_self]
      rfl
    · rw [if_neg (by exact_mod_cast hqp), padicValNat.eq_zero_of_not_dvd]
      · rfl
      · intro hdvd
        exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm

theorem legendre_column {p : ℕ} [hp : Fact p.Prime] {c : ℤ} (hc : IsColumn c) (hcp : c ≠ p) :
    ¬ (p : ℤ) ∣ c := by
  rcases hc with rfl | ⟨q, hq, rfl⟩
  · intro h
    have h1 : (p : ℤ) ∣ 1 := dvd_neg.mp h
    have h2 : p ∣ 1 := by exact_mod_cast h1
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp h2)
  · intro h
    have h' : p ∣ q := by exact_mod_cast h
    exact hcp (by rw [(Nat.prime_dvd_prime_iff_eq hp.out hq).mp h'])

theorem minusOneBit_odd (z : ℤ) (hz : z % 2 = 1) :
    minusOneBit (z : ZMod (2 ^ 4)) = Binary.scalar (z % 4 == 3) := by
  have h16 : (z : ZMod (2 ^ 4)) = (((z % 16).toNat : ℕ) : ZMod (2 ^ 4)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num))]
    exact (ZMod.intCast_mod z (2 ^ 4)).symm
  have key : ∀ r : Fin 16, (r : ℕ) % 2 = 1 →
      minusOneBit ((r : ℕ) : ZMod (2 ^ 4)) = Binary.scalar ((r : ℕ) % 4 == 3) := by decide
  have hr : (z % 16).toNat < 16 := by omega
  have hb : ((z % 16).toNat % 4 == 3) = (z % 4 == 3) := by
    rcases (by omega : z % 4 = 3 ∨ z % 4 = 1) with h | h
    · have h' : (z % 16).toNat % 4 = 3 := by omega
      simp [h, h']
    · have h' : (z % 16).toNat % 4 = 1 := by omega
      simp [h, h']
  rw [h16, key ⟨_, hr⟩ (by simp only; omega)]
  exact congrArg Binary.scalar hb

theorem twoBit_odd (z : ℤ) (hz : z % 2 = 1) :
    twoBit (z : ZMod (2 ^ 4)) = Binary.scalar (z % 8 == 3 || z % 8 == 5) := by
  have h16 : (z : ZMod (2 ^ 4)) = (((z % 16).toNat : ℕ) : ZMod (2 ^ 4)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num))]
    exact (ZMod.intCast_mod z (2 ^ 4)).symm
  have key : ∀ r : Fin 16, (r : ℕ) % 2 = 1 → twoBit ((r : ℕ) : ZMod (2 ^ 4)) =
      Binary.scalar ((r : ℕ) % 8 == 3 || (r : ℕ) % 8 == 5) := by decide
  have hr : (z % 16).toNat < 16 := by omega
  have hb : ((z % 16).toNat % 8 == 3 || (z % 16).toNat % 8 == 5) =
      (z % 8 == 3 || z % 8 == 5) := by
    rcases (by omega : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7) with h | h | h | h
    · have h' : (z % 16).toNat % 8 = 1 := by omega
      simp [h, h']
    · have h' : (z % 16).toNat % 8 = 3 := by omega
      simp [h, h']
    · have h' : (z % 16).toNat % 8 = 5 := by omega
      simp [h, h']
    · have h' : (z % 16).toNat % 8 = 7 := by omega
      simp [h, h']
  rw [h16, key ⟨_, hr⟩ (by simp only; omega)]
  exact congrArg Binary.scalar hb

theorem oddResidue_column {c : ℤ} (hc : IsColumn c) (hc2 : c ≠ 2) :
    oddResidue (c : ℚ) = (c : ZMod (2 ^ 4)) ∧ c % 2 = 1 := by
  have hv : padicValRat 2 (c : ℚ) = 0 := by
    rw [padicValRat_column Nat.prime_two hc, if_neg (by exact_mod_cast hc2)]
  refine ⟨by rw [oddResidue_of_valuation_zero hv, res16_intCast], ?_⟩
  rcases hc with rfl | ⟨q, hq, rfl⟩
  · rfl
  · rcases hq.eq_two_or_odd with h | h
    · exact absurd (by rw [h]; rfl) hc2
    · omega

theorem oddResidue_two : oddResidue (2 : ℚ) = 1 := by
  have hv : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat_two_pow 1
    rwa [pow_one] at this
  have h : normalizedUnit 2 (2 : ℚ) = 1 := by
    simp [normalizedUnit, hv]
  rw [oddResidue, h, res16_one]

/-- Every computed entry is the value of the functional on the column. -/
theorem Row.lin_column (r : Row) (hr : r.WellFormed) {c : ℤ} (hc : IsColumn c) :
    r.lin (Additive.ofMul (rationalSquareClass (c : ℚ))) = Binary.scalar (r.entry c) := by
  have hc0 := hc.ne_zero
  cases r with
  | real =>
    change squareClassSign _ = _
    rw [squareClassSign_apply hc0]
    simp only [Row.entry, Int.cast_lt_zero, Binary.scalar, decide_eq_true_eq]
  | parity p =>
    have hp : p.Prime := hr
    have : Fact p.Prime := ⟨hp⟩
    simp only [Row.lin]
    rw [dite_eq_left hp]
    change primeParity p hp _ = _
    rw [primeParity_apply hp hc0, padicValRat_column hp hc]
    by_cases hcp : c = p
    · simp [Row.entry, hcp, Binary.scalar]
    · simp [Row.entry, hcp, Binary.scalar]
  | charVal p b =>
    obtain ⟨hp, hp2⟩ : p.Prime ∧ p ≠ 2 := hr
    have : Fact p.Prime := ⟨hp⟩
    simp only [Row.lin]
    rw [dite_eq_left hp]
    simp only [characterValuationLinear, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    change unitCharacterParity p _ + Binary.scalar b * primeParity p hp _ = _
    rw [primeParity_apply hp hc0, padicValRat_column hp hc]
    by_cases hcp : c = p
    · subst hcp
      have hcast : (((p : ℤ)) : ℚ) = (p : ℚ) := by norm_cast
      rw [hcast, unitCharacterParity_prime_self, ite_eq_left rfl]
      simp [Row.entry]
    · rw [unitCharacterParity_apply p hc0, unitCharacter_int_of_not_dvd p (legendre_column hc hcp),
        quadraticCharacterBit_legendreSym hp2 (legendre_column hc hcp), ite_eq_right hcp]
      simp [Row.entry, hcp]
  | minusOne =>
    change residueBitLinear minusOneBit_residueBit _ = _
    rw [residueBitLinear_apply minusOneBit_residueBit hc0]
    by_cases hc2 : c = 2
    · subst hc2
      rw [show ((2 : ℤ) : ℚ) = 2 by norm_num, oddResidue_two]
      decide
    · obtain ⟨h1, h2⟩ := oddResidue_column hc hc2
      rw [h1, minusOneBit_odd c h2]
      by_cases hm : c = -1
      · subst hm
        rfl
      · simp [Row.entry, hm, hc2]
  | two =>
    change residueBitLinear twoBit_residueBit _ = _
    rw [residueBitLinear_apply twoBit_residueBit hc0]
    by_cases hc2 : c = 2
    · subst hc2
      rw [show ((2 : ℤ) : ℚ) = 2 by norm_num, oddResidue_two]
      decide
    · obtain ⟨h1, h2⟩ := oddResidue_column hc hc2
      rw [h1, twoBit_odd c h2]
      by_cases hm : c = -1
      · subst hm
        rfl
      · simp [Row.entry, hm, hc2]

/-! ## Rows as binary codes -/

/-- The columns: the sign, then the primes. -/
def columnsZ (P : List ℕ) : List ℤ := -1 :: P.map (fun p : ℕ => (p : ℤ))

/-- The binary code of a row on the columns `-1, P`. -/
def Row.code (r : Row) (P : List ℕ) : ℕ := ofBits ((columnsZ P).map r.entry)

/-- The primes of a list, indexed. -/
def primesOf (P : List ℕ) : Fin P.length → ℕ := fun i => P[i]

theorem Row.characterRow (r : Row) (hr : r.WellFormed) (P : List ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    squareClassCharacterRow r.lin (signedPrimeColumns (primesOf P)) =
      Binary.vector (P.length + 1) (r.code P) := by
  funext i
  simp only [squareClassCharacterRow, Binary.vector, Row.code, testBit_ofBits]
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := r.lin_column hr (c := -1) (Or.inl rfl)
    rw [show ((-1 : ℤ) : ℚ) = -1 by norm_num] at h
    simpa [columnsZ] using h
  · have h := r.lin_column hr (c := ((P[j] : ℕ) : ℤ))
      (Or.inr ⟨_, hP _ (List.getElem_mem _), rfl⟩)
    rw [show (((P[j] : ℕ) : ℤ) : ℚ) = ((P[j] : ℕ) : ℚ) by norm_cast] at h
    simpa [columnsZ, primesOf, List.getD_eq_getElem?_getD] using h

end CongruentNumberCurves.RankV2
