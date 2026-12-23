/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.ExactRankShift
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Classes `d = 2` and `d = 226`: the hypothesis `hP` of `classZ` / `classG` for each cone

For a cone with tangent `T`, `S` and form `R` (linear in the variables), the adjugate gives `det·a` and
`det·b` (rational cones, variables `(X, a, b)` with `a, b` coprime) or `det·M` and `det·e` (gaussian
cones, variables `(M, e, L)` with `M, e` coprime integers and `L = a + b·i`) as combinations of `T`, `S`,
`R`. So a prime dividing `T`, `S` and `R` divides `det`, and `det ∣ 226^k`.
Data: `clases_2_226/certs.json`; identities `T·S − c·R² = D·Q` checked with sympy (`cd/cones.py`).
In case B of `d = 2` the variable `X` is `M′` (`M = 113·M′`).
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.Class113

/-- Rational cones: a prime dividing `T`, `S`, `R` is `2` or `113`. -/
theorem cd_genZ {a b T S R D : ℤ} (hab : IsCoprime a b) {k : ℕ} (hk : D ∣ 226 ^ k)
    (ha : ∃ x y z : ℤ, D * a = x * T + y * S + z * R)
    (hb : ∃ x y z : ℤ, D * b = x * T + y * S + z * R) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ T → (p : ℤ) ∣ S → (p : ℤ) ∣ R → p = 2 ∨ p = 113 := by
  intro p hp hT hS hR
  obtain ⟨x, y, z, hxa⟩ := ha
  obtain ⟨x', y', z', hxb⟩ := hb
  have h1 : (p : ℤ) ∣ D * a := hxa ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hT _)
    (dvd_mul_of_dvd_right hS _)) (dvd_mul_of_dvd_right hR _)
  have h2 : (p : ℤ) ∣ D * b := hxb ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hT _)
    (dvd_mul_of_dvd_right hS _)) (dvd_mul_of_dvd_right hR _)
  obtain ⟨u, v, huv⟩ := hab
  have hD : (p : ℤ) ∣ D := by
    have : D = u * (D * a) + v * (D * b) := by linear_combination (-D) * huv
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h226 : (p : ℤ) ∣ ((226 : ℕ) : ℤ) := by
    have := hpz.dvd_of_dvd_pow (hD.trans hk)
    exact_mod_cast this
  have hn : p ∣ 226 := Int.natCast_dvd_natCast.mp h226
  have hmem : p ∈ Nat.divisors 226 := Nat.mem_divisors.mpr ⟨hn, by norm_num⟩
  rw [show Nat.divisors 226 = {1, 2, 113, 226} from by decide +kernel] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact absurd hp Nat.not_prime_one
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hp (by norm_num)

/-- Gaussian cones: a prime dividing `T`, `S`, `R` divides `226`. -/
theorem cd_genG {M e : ℤ} (hMe : IsCoprime M e) {T S R D : GaussianInt}
    (hk : D ∣ (226 : GaussianInt) * 226)
    (hM : ∃ x y z : GaussianInt, D * M = x * T + y * S + z * R)
    (he : ∃ x y z : GaussianInt, D * e = x * T + y * S + z * R) :
    ∀ p : GaussianInt, Prime p → p ∣ T → p ∣ S → p ∣ R → p ∣ (226 : GaussianInt) := by
  intro p hp hT hS hR
  obtain ⟨x, y, z, hxM⟩ := hM
  obtain ⟨x', y', z', hxe⟩ := he
  have h1 : p ∣ D * M := hxM ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hT _)
    (dvd_mul_of_dvd_right hS _)) (dvd_mul_of_dvd_right hR _)
  have h2 : p ∣ D * e := hxe ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hT _)
    (dvd_mul_of_dvd_right hS _)) (dvd_mul_of_dvd_right hR _)
  obtain ⟨u, v, huv⟩ := hMe
  have huv' : (u : GaussianInt) * M + (v : GaussianInt) * e = 1 := by exact_mod_cast congrArg (Int.cast (R := GaussianInt)) huv
  have hD : p ∣ D := by
    have : D = (u : GaussianInt) * (D * M) + (v : GaussianInt) * (D * e) := by
      linear_combination (-D) * huv'
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  rcases hp.dvd_or_dvd (hD.trans hk) with h | h <;> exact h

/-- `226 t=2`, cone A (variables `(M, a, b)`), det `-4`. -/
theorem cd_hP_226_t2_A {M a b : ℤ} (hab : IsCoprime a b) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (-1 * M + 8 * a + 7 * b) → (p : ℤ) ∣ (-2 * M + -16 * a + -14 * b) →
      (p : ℤ) ∣ (0 * M + -1 * a + -1 * b) → p = 2 ∨ p = 113 :=
  cd_genZ hab (D := -4) (k := 2) ⟨-12769, by norm_num⟩ ⟨-2, 1, -28, by ring⟩
    ⟨2, -1, 32, by ring⟩

/-- `226 t=2`, cone E (variables `(e, a, b)`), det `-16384`. -/
theorem cd_hP_226_t2_E {e a b : ℤ} (hab : IsCoprime a b) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (-7 * e + -9 * a + -22 * b) → (p : ℤ) ∣ (-57 * e + 41 * a + 502 * b) →
      (p : ℤ) ∣ (1 * e + -1 * a + 10 * b) → p = 2 ∨ p = 113 :=
  cd_genZ hab (D := -16384) (k := 14) ⟨-55347525466347647961440563489, by norm_num⟩ ⟨1072, -48, 4768, by ring⟩
    ⟨16, -16, -800, by ring⟩

/-- `226 t=2`, gaussian cone (variables `(M, e, L)`), det `-3616 + 3164*I`. -/
theorem cd_hP_226_t2_G {M e : ℤ} {L : GaussianInt} (hMe : IsCoprime M e) :
    ∀ p : GaussianInt, Prime p → p ∣ ((⟨0, -3⟩ : GaussianInt) * M + (⟨1, 4⟩ : GaussianInt) * e + (⟨-7, -8⟩ : GaussianInt) * L) →
      p ∣ ((⟨-45, 3⟩ : GaussianInt) * M + (⟨59, -19⟩ : GaussianInt) * e + (⟨113, -113⟩ : GaussianInt) * L) →
      p ∣ ((⟨1, 4⟩ : GaussianInt) * M + (⟨-3, 0⟩ : GaussianInt) * e + (⟨0, 0⟩ : GaussianInt) * L) → p ∣ (226 : GaussianInt) :=
  cd_genG hMe (D := (⟨-3616, 3164⟩ : GaussianInt)) ⟨(⟨-8, -7⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp⟩
    ⟨(⟨339, -339⟩ : GaussianInt), (⟨21, 24⟩ : GaussianInt), (⟨1130, 678⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp <;> ring⟩
    ⟨(⟨565, 339⟩ : GaussianInt), (⟨-25, 36⟩ : GaussianInt), (⟨678, 678⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp <;> ring⟩

/-- `226 t=226`, cone A (variables `(M, a, b)`), det `-3616`. -/
theorem cd_hP_226_t226_A {M a b : ℤ} (hab : IsCoprime a b) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (-7 * M + -2 * a + 1 * b) → (p : ℤ) ∣ (-105 * M + 30 * a + 11 * b) →
      (p : ℤ) ∣ (13 * M + 0 * a + 7 * b) → p = 2 ∨ p = 113 :=
  cd_genZ hab (D := -3616) (k := 5) ⟨-163047361, by norm_num⟩ ⟨878, -62, -28, by ring⟩
    ⟨-390, -26, -420, by ring⟩

/-- `226 t=226`, cone E (variables `(e, a, b)`), det `-452`. -/
theorem cd_hP_226_t226_E {e a b : ℤ} (hab : IsCoprime a b) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (-1 * e + -1 * a + 0 * b) → (p : ℤ) ∣ (-226 * e + 226 * a + 0 * b) →
      (p : ℤ) ∣ (0 * e + -15 * a + 1 * b) → p = 2 ∨ p = 113 :=
  cd_genZ hab (D := -452) (k := 2) ⟨-113, by norm_num⟩ ⟨226, -1, 0, by ring⟩
    ⟨3390, -15, -452, by ring⟩

/-- `226 t=226`, gaussian cone (variables `(M, e, L)`), det `-452`. -/
theorem cd_hP_226_t226_G {M e : ℤ} {L : GaussianInt} (hMe : IsCoprime M e) :
    ∀ p : GaussianInt, Prime p → p ∣ ((⟨4, 1⟩ : GaussianInt) * M + (⟨-3, 0⟩ : GaussianInt) * e + (⟨1, 0⟩ : GaussianInt) * L) →
      p ∣ ((⟨59, 19⟩ : GaussianInt) * M + (⟨-45, -3⟩ : GaussianInt) * e + (⟨-15, -1⟩ : GaussianInt) * L) →
      p ∣ ((⟨0, 3⟩ : GaussianInt) * M + (⟨-4, -1⟩ : GaussianInt) * e + (⟨0, 0⟩ : GaussianInt) * L) → p ∣ (226 : GaussianInt) :=
  cd_genG hMe (D := (⟨-452, 0⟩ : GaussianInt)) ⟨(⟨-113, 0⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp⟩
    ⟨(⟨-59, -19⟩ : GaussianInt), (⟨-4, -1⟩ : GaussianInt), (⟨90, 6⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp <;> ring⟩
    ⟨(⟨3, -45⟩ : GaussianInt), (⟨0, -3⟩ : GaussianInt), (⟨118, 38⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp <;> ring⟩

/-- `2 A (G=1,t=-1)`, cone A (variables `(M, a, b)`), det `2`. -/
theorem cd_hP_2A_A {M a b : ℤ} (hab : IsCoprime a b) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (1 * M + 1 * a + 1 * b) → (p : ℤ) ∣ (-1 * M + 1 * a + 1 * b) →
      (p : ℤ) ∣ (0 * M + -1 * a + 0 * b) → p = 2 ∨ p = 113 :=
  cd_genZ hab (D := 2) (k := 1) ⟨113, by norm_num⟩ ⟨0, 0, -2, by ring⟩
    ⟨1, 1, 2, by ring⟩

/-- `2 A (G=1,t=-1)`, cone E (variables `(e, a, b)`), det `25538`. -/
theorem cd_hP_2A_E {e a b : ℤ} (hab : IsCoprime a b) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (113 * e + -7 * a + 11 * b) → (p : ℤ) ∣ (-113 * e + -7 * a + 11 * b) →
      (p : ℤ) ∣ (0 * e + -9 * a + -2 * b) → p = 2 ∨ p = 113 :=
  cd_genZ hab (D := 25538) (k := 2) ⟨2, by norm_num⟩ ⟨-226, -226, -2486, by ring⟩
    ⟨1017, 1017, -1582, by ring⟩

/-- `2 A (G=1,t=-1)`, gaussian cone (variables `(M, e, L)`), det `-25538`. -/
theorem cd_hP_2A_G {M e : ℤ} {L : GaussianInt} (hMe : IsCoprime M e) :
    ∀ p : GaussianInt, Prime p → p ∣ ((⟨3, 4⟩ : GaussianInt) * M + (⟨0, -113⟩ : GaussianInt) * e + (⟨13, -5⟩ : GaussianInt) * L) →
      p ∣ ((⟨4, -3⟩ : GaussianInt) * M + (⟨113, 0⟩ : GaussianInt) * e + (⟨-5, -13⟩ : GaussianInt) * L) →
      p ∣ ((⟨9, 4⟩ : GaussianInt) * M + (⟨0, 0⟩ : GaussianInt) * e + (⟨4, -3⟩ : GaussianInt) * L) → p ∣ (226 : GaussianInt) :=
  cd_genG hMe (D := (⟨-25538, 0⟩ : GaussianInt)) ⟨(⟨-2, 0⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp⟩
    ⟨(⟨452, -339⟩ : GaussianInt), (⟨339, 452⟩ : GaussianInt), (⟨-2938, 1130⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp <;> ring⟩
    ⟨(⟨0, -113⟩ : GaussianInt), (⟨-113, 0⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp <;> ring⟩

/-- `2 B (G=113,t=-1, M=113M')`, cone A (variables `(M, a, b)`), det `25538`. -/
theorem cd_hP_2B_A {M a b : ℤ} (hab : IsCoprime a b) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (113 * M + 7 * a + 11 * b) → (p : ℤ) ∣ (-113 * M + 7 * a + 11 * b) →
      (p : ℤ) ∣ (0 * M + -9 * a + 2 * b) → p = 2 ∨ p = 113 :=
  cd_genZ hab (D := 25538) (k := 2) ⟨2, by norm_num⟩ ⟨226, 226, -2486, by ring⟩
    ⟨1017, 1017, 1582, by ring⟩

/-- `2 B (G=113,t=-1, M=113M')`, cone E (variables `(e, a, b)`), det `2`. -/
theorem cd_hP_2B_E {e a b : ℤ} (hab : IsCoprime a b) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (1 * e + -1 * a + 1 * b) → (p : ℤ) ∣ (-1 * e + -1 * a + 1 * b) →
      (p : ℤ) ∣ (0 * e + -1 * a + 0 * b) → p = 2 ∨ p = 113 :=
  cd_genZ hab (D := 2) (k := 1) ⟨113, by norm_num⟩ ⟨0, 0, -2, by ring⟩
    ⟨1, 1, -2, by ring⟩

/-- `2 B (G=113,t=-1, M=113M')`, gaussian cone (variables `(M, e, L)`), det `25538`. -/
theorem cd_hP_2B_G {M e : ℤ} {L : GaussianInt} (hMe : IsCoprime M e) :
    ∀ p : GaussianInt, Prime p → p ∣ ((⟨0, -113⟩ : GaussianInt) * M + (⟨3, -4⟩ : GaussianInt) * e + (⟨-13, -5⟩ : GaussianInt) * L) →
      p ∣ ((⟨0, -113⟩ : GaussianInt) * M + (⟨-3, 4⟩ : GaussianInt) * e + (⟨13, 5⟩ : GaussianInt) * L) →
      p ∣ ((⟨0, 0⟩ : GaussianInt) * M + (⟨-4, -9⟩ : GaussianInt) * e + (⟨-3, 4⟩ : GaussianInt) * L) → p ∣ (226 : GaussianInt) :=
  cd_genG hMe (D := (⟨25538, 0⟩ : GaussianInt)) ⟨(⟨2, 0⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp⟩
    ⟨(⟨0, 113⟩ : GaussianInt), (⟨0, 113⟩ : GaussianInt), (⟨0, 0⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp <;> ring⟩
    ⟨(⟨-452, -339⟩ : GaussianInt), (⟨452, 339⟩ : GaussianInt), (⟨-1130, 2938⟩ : GaussianInt), by apply Zsqrtd.ext <;> simp <;> ring⟩

end CongruentNumberCurves.RankV2.Class113
