/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.ExactRankShift
public import CongruentNumberCurves.RankV2.HardPrimes.CheckDp
public import CongruentNumberCurves.RankV2.HardPrimes.P409.ClassLemma

/-!
# The class `d = 409` of `E′ : Y² = X³ + 4·409²·X` (written by `gen_dp.py`)

`N² = 409·M⁴ + 1636·e⁴` has no solution with `M, e` coprime. `reduce` with `(r, s) = (3, 20)` leaves
`t ∈ {-1, -409}`; `(M + e)² + e²` lies in a class `δ ∈ {1, 2, 409, 818}` (the cover); each tangent of the cone
`t·M² = q1(3, 20, a, b)` has its square classes by `classZ`; the check `CheckDp.caseCheck` modulo `32` is run by
the kernel.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes.P409

open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.HardPrimes

/-! ## The class of `A = (M + e)² + e²`

`409·A·B = N²` with `B = (M − e)² + e²`, and `8` is a combination of `A` and `B`, so `A = δ·w²` with
`δ ∈ {1, 2, 409, 818}`. -/

theorem coprime_of_odd' {F G : ℤ} {k : ℕ} (hF : Odd F) (h : ∃ x y : ℤ, x * F + y * G = 2 ^ k) :
    IsCoprime F G := by
  obtain ⟨x, y, hxy⟩ := h
  have h2 : IsCoprime F 2 := by
    obtain ⟨m, hm⟩ := hF
    exact ⟨1, -m, by rw [hm]; ring⟩
  obtain ⟨a, b, hab⟩ := h2.pow_right (n := k)
  exact ⟨a + b * x, b * y, by linear_combination hab + b * hxy⟩

theorem primeP : Prime (409 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem sq_of_pos' {P Q N : ℤ} (hc : IsCoprime P Q) (hP : 0 < P) (h : N * N = P * Q) :
    ∃ w : ℤ, P = w * w := by
  obtain ⟨w, hw | hw⟩ :=
    Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) (by rw [← h]; ring)
  · exact ⟨w, by rw [hw]; ring⟩
  · exfalso
    nlinarith [sq_nonneg w]

/-- From `N² = 409·A·B` with `A, B` coprime and `A > 0`: `A = w²` or `A = 409·w²`. -/
theorem class_p {A B N : ℤ} (hA : 0 < A) (hc : IsCoprime A B) (h : N * N = 409 * (A * B)) :
    ∃ w : ℤ, A = w * w ∨ A = 409 * (w * w) := by
  by_cases h113 : (409 : ℤ) ∣ A
  · obtain ⟨A1, rfl⟩ := h113
    have hN : (409 : ℤ) ∣ N :=
      primeP.dvd_of_dvd_pow (n := 2) ⟨409 * (A1 * B), by rw [sq, h]; ring⟩
    obtain ⟨N1, rfl⟩ := hN
    have h1 : N1 * N1 = A1 * B :=
      mul_left_cancel₀ (show (409 * 409 : ℤ) ≠ 0 by norm_num) (by linear_combination h)
    obtain ⟨w, hw⟩ := sq_of_pos' hc.of_mul_left_right (by linarith) h1
    exact ⟨w, Or.inr (by rw [hw])⟩
  · have h1 : IsCoprime A 409 := ((Prime.coprime_iff_not_dvd primeP).mpr h113).symm
    obtain ⟨w, hw⟩ := sq_of_pos' (h1.mul_right hc) hA
      (show N * N = A * (409 * B) by linear_combination h)
    exact ⟨w, Or.inl hw⟩

theorem A_class {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 409 * (M * M * (M * M)) + 1636 * (e * e * (e * e))) :
    ∃ δ w : ℤ, (δ = 1 ∨ δ = 2 ∨ δ = 409 ∨ δ = 818) ∧
      (M + e) * (M + e) + e * e = δ * (w * w) := by
  set A := (M + e) * (M + e) + e * e with hAdef
  set B := (M - e) * (M - e) + e * e with hBdef
  have hAB : N * N = 409 * (A * B) := by rw [hN, hAdef, hBdef]; ring
  obtain ⟨a, b, hab⟩ := hMe.pow (m := 3) (n := 3)
  have h8 : (2 * a * (2 * M - 2 * e) + b * (2 * e - M)) * A +
      (2 * a * (2 * M + 2 * e) + b * (M + 2 * e)) * B = 2 ^ 3 := by
    rw [hAdef, hBdef]; linear_combination 8 * hab
  have hA0 : 0 < A := by
    rcases (show 0 ≤ A from add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [hAdef] at h
      have h1 : (M + e) * (M + e) = 0 := by nlinarith [mul_self_nonneg (M + e), mul_self_nonneg e]
      have h2 : e * e = 0 := by nlinarith [mul_self_nonneg (M + e), mul_self_nonneg e]
      have he : e = 0 := mul_self_eq_zero.mp h2
      have hM : M = 0 := by have := mul_self_eq_zero.mp h1; linarith
      rw [he, hM] at hMe
      exact not_isCoprime_zero_zero hMe
  rcases Int.even_or_odd M with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- `M` even, so `e` odd and `A = 2·A'`, `B = 2·B'`
    obtain ⟨l, hl⟩ : Odd e := by
      rcases Int.even_or_odd e with ⟨l, hl⟩ | h
      · exfalso
        exact not_both_dvd Nat.prime_two hMe
          ⟨⟨k, by rw [hk]; push_cast; ring⟩, ⟨l, by rw [hl]; push_cast; ring⟩⟩
      · exact h
    have hA2 : A = 2 * (2 * k * k + 2 * k * e + e * e) := by rw [hAdef, hk]; ring
    have hB2 : B = 2 * (2 * k * k - 2 * k * e + e * e) := by rw [hBdef, hk]; ring
    have hA'o : Odd (2 * k * k + 2 * k * e + e * e) :=
      ⟨k * k + 2 * k * l + k + 2 * l * l + 2 * l, by rw [hl]; ring⟩
    have hc : IsCoprime (2 * k * k + 2 * k * e + e * e) (2 * k * k - 2 * k * e + e * e) :=
      coprime_of_odd' (k := 2) hA'o ⟨2 * a * (2 * M - 2 * e) + b * (2 * e - M),
        2 * a * (2 * M + 2 * e) + b * (M + 2 * e), by
          rw [hA2, hB2] at h8
          exact mul_left_cancel₀ two_ne_zero (by linear_combination h8)⟩
    have hN2 : (2 : ℤ) ∣ N := Int.prime_two.dvd_of_dvd_pow (n := 2)
      ⟨818 * ((2 * k * k + 2 * k * e + e * e) * (2 * k * k - 2 * k * e + e * e)),
        by rw [sq, hAB, hA2, hB2]; ring⟩
    obtain ⟨N', hN'⟩ := hN2
    have h' : N' * N' = 409 * ((2 * k * k + 2 * k * e + e * e) * (2 * k * k - 2 * k * e + e * e)) :=
      mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) (by
        rw [hN', hA2, hB2] at hAB; linear_combination hAB)
    obtain ⟨w, hw | hw⟩ := class_p (by linarith) hc h'
    · exact ⟨2, w, by norm_num, by rw [hA2, hw]⟩
    · exact ⟨818, w, by norm_num, by rw [hA2, hw]; ring⟩
  · -- `M` odd, so `A` odd
    have hAo : Odd A := ⟨2 * k * k + 2 * k + (2 * k + 1) * e + e * e, by rw [hAdef, hk]; ring⟩
    obtain ⟨w, hw | hw⟩ := class_p hA0 (coprime_of_odd' hAo ⟨_, _, h8⟩) hAB
    · exact ⟨1, w, by norm_num, by rw [hw]; ring⟩
    · exact ⟨409, w, by norm_num, hw⟩



/-! ## Step 2: the cover -/

/-- `(t₁, r, s)` for the four classes `δ` and every `t₁ ∣ 2δ` (same order as `LLcov`). -/
def Tcov : List (Int × Int × Int) :=
  [(1, 1, 0), (-1, 1, 0), (2, 1, 0), (-2, 1, 0), (1, 1, 1), (-1, 1, 1), (2, 1, 1), (-2, 1, 1), (4, 1, 1), (-4, 1, 1), (1, 3, 20), (-1, 3, 20), (2, 3, 20), (-2, 3, 20), (409, 3, 20), (-409, 3, 20), (818, 3, 20), (-818, 3, 20), (1, 23, 17), (-1, 23, 17), (2, 23, 17), (-2, 23, 17), (4, 23, 17), (-4, 23, 17), (409, 23, 17), (-409, 23, 17), (818, 23, 17), (-818, 23, 17), (1636, 23, 17), (-1636, 23, 17)]

theorem p2_cover_rs {M e w r s : ℤ} (hMe : IsCoprime M e) (hd : 0 < r * r + s * s)
    (hA : (M + e) * (M + e) + e * e = (r * r + s * s) * (w * w)) :
    ∃ t1 a1 b1 : ℤ, t1 ≠ 0 ∧ t1 ∣ 2 * (r * r + s * s) ∧ ¬((2 : ℤ) ∣ a1 ∧ (2 : ℤ) ∣ b1) ∧
      t1 * (M + e) = q1 r s a1 b1 ∧ t1 * e = q2 r s a1 b1 := by
  have hX : ¬(M + e = 0 ∧ e = 0) := by
    rintro ⟨h1, h2⟩
    have hM : M = 0 := by linarith
    rw [hM, h2] at hMe
    exact not_isCoprime_zero_zero hMe
  obtain ⟨a1, b1, hab, hq⟩ := param (r := r) (s := s) (Z := w) hA hX
  have hc : IsCoprime (M + e) e := by
    obtain ⟨u, v, huv⟩ := hMe
    exact ⟨u, v - u, by linear_combination huv⟩
  obtain ⟨t, h1, h2⟩ := proportional hc hq
  have ht : t ∣ 2 * (r * r + s * s) := t_dvd hab ⟨M + e, h1⟩ ⟨e, h2⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact q_not_both_zero hd hab ⟨by rw [h1]; ring, by rw [h2]; ring⟩
  have h2ab := not_both_dvd Nat.prime_two hab
  push_cast at h2ab
  exact ⟨t, a1, b1, ht0, ht, h2ab, h1.symm, h2.symm⟩

theorem cover {M e δ w : ℤ} (hMe : IsCoprime M e) (hδ : δ = 1 ∨ δ = 2 ∨ δ = 409 ∨ δ = 818)
    (hA : (M + e) * (M + e) + e * e = δ * (w * w)) :
    ∃ t1 r s a1 b1 : ℤ, (t1, r, s) ∈ Tcov ∧ ¬((2 : ℤ) ∣ a1 ∧ (2 : ℤ) ∣ b1) ∧
      t1 * (M + e) = q1 r s a1 b1 ∧ t1 * e = q2 r s a1 b1 := by
  rcases hδ with rfl | rfl | rfl | rfl
  · obtain ⟨t1, a1, b1, -, htd, hab, h1, h2⟩ :=
      p2_cover_rs (M := M) (e := e) (w := w) (r := 1) (s := 0) hMe (by norm_num) (by linear_combination hA)
    obtain ⟨htd', hte⟩ := divisor_cases (k := 2) (by have := htd; norm_num at this ⊢; exact this)
      (by norm_num)
    rw [show Nat.divisors 2 = {1, 2} from by decide +kernel] at htd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at htd'
    refine ⟨t1, 1, 0, a1, b1, ?_, hab, h1, h2⟩
    rcases htd' with hy | hy <;> rw [hy] at hte <;> push_cast at hte <;> rcases hte with rfl | rfl <;>
      decide
  · obtain ⟨t1, a1, b1, -, htd, hab, h1, h2⟩ :=
      p2_cover_rs (M := M) (e := e) (w := w) (r := 1) (s := 1) hMe (by norm_num) (by linear_combination hA)
    obtain ⟨htd', hte⟩ := divisor_cases (k := 4) (by have := htd; norm_num at this ⊢; exact this)
      (by norm_num)
    rw [show Nat.divisors 4 = {1, 2, 4} from by decide +kernel] at htd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at htd'
    refine ⟨t1, 1, 1, a1, b1, ?_, hab, h1, h2⟩
    rcases htd' with hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;> rcases hte with rfl | rfl <;>
      decide
  · obtain ⟨t1, a1, b1, -, htd, hab, h1, h2⟩ :=
      p2_cover_rs (M := M) (e := e) (w := w) (r := 3) (s := 20) hMe (by norm_num) (by linear_combination hA)
    obtain ⟨htd', hte⟩ := divisor_cases (k := 818) (by have := htd; norm_num at this ⊢; exact this)
      (by norm_num)
    rw [show Nat.divisors 818 = {1, 2, 409, 818} from by decide +kernel] at htd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at htd'
    refine ⟨t1, 3, 20, a1, b1, ?_, hab, h1, h2⟩
    rcases htd' with hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;> rcases hte with rfl | rfl <;>
      decide
  · obtain ⟨t1, a1, b1, -, htd, hab, h1, h2⟩ :=
      p2_cover_rs (M := M) (e := e) (w := w) (r := 23) (s := 17) hMe (by norm_num) (by linear_combination hA)
    obtain ⟨htd', hte⟩ := divisor_cases (k := 1636) (by have := htd; norm_num at this ⊢; exact this)
      (by norm_num)
    rw [show Nat.divisors 1636 = {1, 2, 4, 409, 818, 1636} from by decide +kernel] at htd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at htd'
    refine ⟨t1, 23, 17, a1, b1, ?_, hab, h1, h2⟩
    rcases htd' with hy | hy | hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;> rcases hte with rfl | rfl <;>
      decide



/-! ## From the 16 cases of `reduce` to two -/

theorem p4_q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem p4_q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring

/-- n = 409, d = 409, G = 1, t = 2: no points modulo 2^2. -/
theorem p4_case_409_409_G1_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 1 * q1 3 20 a b) (h2 : 4 * (e * e) = 1 * q2 3 20 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 4) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 409, G = 1, t = -2: no points modulo 2^2. -/
theorem p4_case_409_409_G1_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 1 * q1 3 20 a b) (h2 : (-4) * (e * e) = 1 * q2 3 20 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 4) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 409, G = 1, t = 818: no points modulo 2^2. -/
theorem p4_case_409_409_G1_t818 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 818 * (M * M) = 1 * q1 3 20 a b) (h2 : 1636 * (e * e) = 1 * q2 3 20 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 4) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 409, G = 1, t = -818: no points modulo 2^2. -/
theorem p4_case_409_409_G1_tm818 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-818) * (M * M) = 1 * q1 3 20 a b) (h2 : (-1636) * (e * e) = 1 * q2 3 20 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 4) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 409, G = 2, t = 1: no points modulo 2^2. -/
theorem p4_case_409_409_G2_t1 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 1 * (M * M) = 2 * q1 3 20 a b) (h2 : 2 * (e * e) = 2 * q2 3 20 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 2) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 409, G = 2, t = -1: no points modulo 2^2. -/
theorem p4_case_409_409_G2_tm1 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-1) * (M * M) = 2 * q1 3 20 a b) (h2 : (-2) * (e * e) = 2 * q2 3 20 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 8) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 409, G = 2, t = 409: no points modulo 2^2. -/
theorem p4_case_409_409_G2_t409 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 409 * (M * M) = 2 * q1 3 20 a b) (h2 : 818 * (e * e) = 2 * q2 3 20 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 2) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 409, G = 2, t = -409: no points modulo 2^2. -/
theorem p4_case_409_409_G2_tm409 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-409) * (M * M) = 2 * q1 3 20 a b) (h2 : (-818) * (e * e) = 2 * q2 3 20 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 8) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

theorem reduceP {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 409 * (M * M * (M * M)) + 1636 * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 3 20 a b ∧ 2 * -1 * e * e = q2 3 20 a b) ∨
       (-409 * M * M = q1 3 20 a b ∧ 2 * -409 * e * e = q2 3 20 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 3) (s := 20) (m := 2) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 2) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 818)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 2 = {1, 2} from by decide +kernel] at hGd
  rw [show Nat.divisors 818 = {1, 2, 409, 818} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
  · exact ⟨b, -a, hab.symm.neg_right, Or.inl ⟨mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num)
      (by rw [p4_q1_rot]; linear_combination -h1),
      mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩
  · exact ⟨a, b, hab, Or.inl ⟨mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by linear_combination h1),
      mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)⟩⟩
  · exact (p4_case_409_409_G1_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_409_409_G1_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inr ⟨mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num)
      (by rw [p4_q1_rot]; linear_combination -h1),
      mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩
  · exact ⟨a, b, hab, Or.inr ⟨mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by linear_combination h1),
      mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)⟩⟩
  · exact (p4_case_409_409_G1_t818 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_409_409_G1_tm818 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_409_409_G2_t1 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_409_409_G2_tm1 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inl ⟨mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      (by rw [p4_q1_rot]; linear_combination -h1),
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩
  · exact ⟨a, b, hab, Or.inl ⟨mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination h1),
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)⟩⟩
  · exact (p4_case_409_409_G2_t409 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_409_409_G2_tm409 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inr ⟨mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      (by rw [p4_q1_rot]; linear_combination -h1),
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩
  · exact ⟨a, b, hab, Or.inr ⟨mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination h1),
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)⟩⟩


/-! ## Data (written by `gen_dp.py` from `dp.py`) -/

/-- `(t₁, r, s, mask of the pairs (q1, q2) modulo 32)` for the four classes `δ` and every `t₁ ∣ 2δ`. -/
def LLcov : List (Int × Int × Int × Nat) :=
  [(1, 1, 0, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-1, 1, 0, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (2, 1, 0, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-2, 1, 0, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (1, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (-1, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (2, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (-2, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (4, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (-4, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (1, 3, 20, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-1, 3, 20, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (2, 3, 20, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-2, 3, 20, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (409, 3, 20, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-409, 3, 20, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (818, 3, 20, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-818, 3, 20, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (1, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-1, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (2, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-2, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (4, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-4, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (409, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-409, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (818, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-818, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (1636, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-1636, 23, 17, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072)]

def LJ : List (Int × Nat) := LLcov.map fun q => (q.1, q.2.2.2)

theorem ljOk_cov : ljOk 32 LLcov = true := by decide +kernel

theorem Tcov_eq : Tcov = LLcov.map (fun q => (q.1, q.2.1, q.2.2.1)) := by decide +kernel

/-- A tangent of the cone `t·M² = q1(3, 20, a, b)` with `T·S − c·R² = D·(t·M² − q1)`: the square classes of `T`
and `S` (or `T = R = 0`). -/
theorem tan_class {t c D det x1 y1 z1 x2 y2 z2 : ℤ} {k : ℕ} {g : Tan}
    (hc : c ∈ cl_KL) (hc0 : c ≠ 0)
    (hid : ∀ M a b : ℤ, D * (t * M * M - q1 3 20 a b) =
      lin g.T M a b * lin g.S M a b - c * (lin g.R M a b * lin g.R M a b))
    (hk1 : g.KK.map (·.1) = cl_KL) (hk2 : ∀ q ∈ g.KK, q.2.1 = cl_red (c * q.1))
    (hdet : det ∣ 818 ^ k)
    (ha : ∀ M a b : ℤ, det * a = x1 * lin g.T M a b + y1 * lin g.S M a b + z1 * lin g.R M a b)
    (hb : ∀ M a b : ℤ, det * b = x2 * lin g.T M a b + y2 * lin g.S M a b + z2 * lin g.R M a b)
    {M a b : ℤ} (hab : IsCoprime a b) (h1 : t * M * M = q1 3 20 a b) :
    (lin g.T M a b = 0 ∧ lin g.R M a b = 0) ∨
      ∃ q ∈ g.KK, ∃ u v : Int, lin g.T M a b = q.1 * u * u ∧ lin g.S M a b = q.2.1 * v * v := by
  have hTS : lin g.T M a b * lin g.S M a b = c * (lin g.R M a b * lin g.R M a b) := by
    have := hid M a b
    rw [h1, sub_self, mul_zero] at this
    linear_combination -this
  by_cases hT : lin g.T M a b = 0
  · left
    refine ⟨hT, ?_⟩
    rw [hT, zero_mul] at hTS
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTS.symm).resolve_left hc0)
  · right
    obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ hc hT hTS
      (cd_genZ hab hdet ⟨x1, y1, z1, ha M a b⟩ ⟨x2, y2, z2, hb M a b⟩)
    rw [← hk1, List.mem_map] at hκ
    obtain ⟨q, hq, rfl⟩ := hκ
    exact ⟨q, hq, u, v, hu, by rw [hv, hk2 q hq]⟩

theorem even_of_coprime {x y : ℤ} (h : IsCoprime x y) : ¬((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) := by
  simpa using not_both_dvd Nat.prime_two h


/-- Tangent 0 of `t = -1`: `T·S − 409·R² = 64·(t·M² − q1)`, `det = -1024`. -/
def g_m1_0 : Tan := ⟨(15, 31, 66), (23, 7, 226), (-1, -1, -6),
  [(1, 409, 33751571, 33751571), (-1, -409, 2424406145, 2424406145), (2, 818, 262405, 262405), (-2, -818, 1090535425, 1090535425), (409, 1, 33751571, 33751571), (-409, -1, 2424406145, 2424406145), (818, 2, 262405, 262405), (-818, -2, 1090535425, 1090535425)]⟩

theorem g_m1_0_km : kmOk 32 g_m1_0.KK = true := by decide +kernel

theorem g_m1_0_ok {M a b : ℤ} (hab : IsCoprime a b) (h1 : -1 * M * M = q1 3 20 a b) :
    tanOk 32 g_m1_0 M a b = true :=
  tanOk_of (by norm_num) g_m1_0_km (tan_class (t := -1) (c := 409) (D := 64) (det := -1024) (k := 10)
    (by decide +kernel) (by norm_num)
    (fun M a b => by simp only [g_m1_0, lin, q1]; ring) (by decide +kernel) (by decide +kernel)
    ⟨-130988473210595027479940401, by norm_num⟩
    (fun M a b => by simp only [g_m1_0, lin]; ring) (fun M a b => by simp only [g_m1_0, lin]; ring)
    (x1 := -88) (y1 := -24) (z1 := -1872) (x2 := -16) (y2 := -16) (z2 := -608)
    hab h1)


/-- Tangent 1 of `t = -1`: `T·S − 409·R² = 16·(t·M² − q1)`, `det = 128`. -/
def g_m1_1 : Tan := ⟨(4, -19, 263), (-4, -19, 263), (0, -1, 13),
  [(1, 409, 33751571, 33751571), (-1, -409, 2424406145, 2424406145), (2, 818, 262405, 262405), (-2, -818, 1090535425, 1090535425), (409, 1, 33751571, 33751571), (-409, -1, 2424406145, 2424406145), (818, 2, 262405, 262405), (-818, -2, 1090535425, 1090535425)]⟩

theorem g_m1_1_km : kmOk 32 g_m1_1.KK = true := by decide +kernel

theorem g_m1_1_ok {M a b : ℤ} (hab : IsCoprime a b) (h1 : -1 * M * M = q1 3 20 a b) :
    tanOk 32 g_m1_1 M a b = true :=
  tanOk_of (by norm_num) g_m1_1_km (tan_class (t := -1) (c := 409) (D := 16) (det := 128) (k := 7)
    (by decide +kernel) (by norm_num)
    (fun M a b => by simp only [g_m1_1, lin, q1]; ring) (by decide +kernel) (by decide +kernel)
    ⟨1914534320537457769, by norm_num⟩
    (fun M a b => by simp only [g_m1_1, lin]; ring) (fun M a b => by simp only [g_m1_1, lin]; ring)
    (x1 := 52) (y1 := 52) (z1 := -2104) (x2 := 4) (y2 := 4) (z2 := -152)
    hab h1)


def TL_m1 : List Tan := [g_m1_0, g_m1_1]

theorem check_m1 : caseCheck 32 3 20 (-1) TL_m1 LJ = true := by decide +kernel

theorem TL_m1_ok {M a b : ℤ} (hab : IsCoprime a b) (h1 : -1 * M * M = q1 3 20 a b) :
    ∀ g ∈ TL_m1, tanOk 32 g M a b = true := by
  intro g hg
  simp only [TL_m1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact g_m1_0_ok hab h1
  · exact g_m1_1_ok hab h1


/-- Tangent 0 of `t = -409`: `T·S − 1·R² = 1·(t·M² − q1)`, `det = 818`. -/
def g_mp_0 : Tan := ⟨(12, 1, 3), (36, -3, 49), (29, 0, 12),
  [(1, 1, 33751571, 33751571), (-1, -1, 2424406145, 2424406145), (2, 2, 262405, 262405), (-2, -2, 1090535425, 1090535425), (409, 409, 33751571, 33751571), (-409, -409, 2424406145, 2424406145), (818, 818, 262405, 262405), (-818, -818, 1090535425, 1090535425)]⟩

theorem g_mp_0_km : kmOk 32 g_mp_0.KK = true := by decide +kernel

theorem g_mp_0_ok {M a b : ℤ} (hab : IsCoprime a b) (h1 : -409 * M * M = q1 3 20 a b) :
    tanOk 32 g_mp_0 M a b = true :=
  tanOk_of (by norm_num) g_mp_0_km (tan_class (t := -409) (c := 1) (D := 1) (det := 818) (k := 1)
    (by decide +kernel) (by norm_num)
    (fun M a b => by simp only [g_mp_0, lin, q1]; ring) (by decide +kernel) (by decide +kernel)
    ⟨1, by norm_num⟩
    (fun M a b => by simp only [g_mp_0, lin]; ring) (fun M a b => by simp only [g_mp_0, lin]; ring)
    (x1 := 989) (y1 := 57) (z1 := -480) (x2 := 87) (y2 := 29) (z2 := -72)
    hab h1)


def TL_mp : List Tan := [g_mp_0]

theorem check_mp : caseCheck 32 3 20 (-409) TL_mp LJ = true := by decide +kernel

theorem TL_mp_ok {M a b : ℤ} (hab : IsCoprime a b) (h1 : -409 * M * M = q1 3 20 a b) :
    ∀ g ∈ TL_mp, tanOk 32 g M a b = true := by
  intro g hg
  simp only [TL_mp, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl
  exact g_mp_0_ok hab h1


/-! ## Assembly -/

/-- **The class `d = 409`.** `N² = 409·M⁴ + 1636·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart_dp {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 409 * (M * M * (M * M)) + 1636 * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, hcase⟩ := reduceP hMe hN
  obtain ⟨δ, w, hδ, hA⟩ := A_class hMe hN
  obtain ⟨t1, r, s, a1, b1, hT, hab1, h1', h2'⟩ := cover hMe hδ hA
  rw [Tcov_eq, List.mem_map] at hT
  obtain ⟨⟨t1', r', s', m⟩, hq, hq'⟩ := hT
  simp only [Prod.mk.injEq] at hq'
  obtain ⟨e1, e2, e3⟩ := hq'
  subst e1 e2 e3
  have hL : coverOk 32 LJ M e = true :=
    List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨_, hq, rfl⟩,
      cover_of_ok (by norm_num) ljOk_cov hq hab1 (by norm_num) h1' h2'⟩
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_tuple (by norm_num) (by norm_num) check_m1 (even_of_coprime hab) (even_of_coprime hMe) h1 h2
      (TL_m1_ok hab h1) hL
  · exact no_tuple (by norm_num) (by norm_num) check_mp (even_of_coprime hab) (even_of_coprime hMe) h1 h2
      (TL_mp_ok hab h1) hL

end CongruentNumberCurves.RankV2.HardPrimes.P409

