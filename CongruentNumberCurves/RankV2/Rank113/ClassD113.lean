/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.ExactRankShift
public import CongruentNumberCurves.RankV2.ExactRankSD

/-!
# The class `d = 113` of `E′ : Y² = X³ + 4·113²·X`

The finite part: a check modulo `32` that the kernel runs (`decide +kernel`), and its soundness.
For `t ∈ {-1, -113}` it rules out integers `a, b, M, e` with
* `(a, b)` and `(M, e)` not both even,
* `t·M² = q1(7, 8, a, b)` and `2t·e² = q2(7, 8, a, b)`,
* `T = c1·M + c2·a + c3·b = κ·u²` and `S = d1·M + d2·a + d3·b = c·κ·v²` for some `(κ, _) ∈ KK`,
* `t₁·(M + e) = q1(r, s, a₁, b₁)` and `t₁·e = q2(r, s, a₁, b₁)` with `(a₁, b₁)` not both even,
  for some `(t₁, r, s, _) ∈ LL`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.Class113

open CongruentNumberCurves.RankV2.SecondDescent

/-! ## The check -/

def gAB (a b : Nat) : Bool := a % 2 == 0 && b % 2 == 0

def gM (t : Int) (a b M : Nat) : Bool := res 32 (t * M * M - q1 7 8 a b) != 0

def restC (t c1 c2 c3 d1 d2 d3 : Int) (KM : List (Nat × Nat)) (LJ : List (Int × Nat))
    (a b M e : Nat) : Bool :=
  gAB M e || res 32 (2 * t * e * e - q2 7 8 a b) != 0 ||
    !(KM.any fun p => bit p.1 (res 32 (c1 * M + c2 * a + c3 * b)) &&
      bit p.2 (res 32 (d1 * M + d2 * a + d3 * b))) ||
    !(LJ.any fun p => bit p.2 (res 32 (p.1 * (M + e)) * 32 + res 32 (p.1 * e)))

def caseCheck (t c1 c2 c3 d1 d2 d3 : Int) (KM : List (Nat × Nat)) (LJ : List (Int × Nat)) : Bool :=
  allBelow 32 fun a => allBelow 32 fun b => gAB a b ||
    allBelow 32 fun M => gM t a b M ||
      allBelow 32 fun e => restC t c1 c2 c3 d1 d2 d3 KM LJ a b M e

/-- The masks of `KK` contain `κ·w²` and `c·κ·w²`. -/
def kmOk (c : Int) (KK : List (Int × Nat × Nat)) : Bool :=
  KK.all fun q => allBelow 32 fun w =>
    bit q.2.1 (res 32 (q.1 * w * w)) && bit q.2.2 (res 32 (c * q.1 * w * w))

/-- The masks of `LL` contain the pairs `(q1, q2)` of the pairs not both even. -/
def ljOk (LL : List (Int × Int × Int × Nat)) : Bool :=
  LL.all fun q => allBelow 32 fun x => allBelow 32 fun y =>
    gAB x y || bit q.2.2.2 (res 32 (q1 q.2.1 q.2.2.1 x y) * 32 + res 32 (q2 q.2.1 q.2.2.1 x y))

/-! ## Soundness -/

theorem q1_modEq {n r s a b a' b' : Int} (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    q1 r s a b ≡ q1 r s a' b' [ZMOD n] := by
  unfold q1
  exact (((ha.mul ha).sub (hb.mul hb)).mul_left r).sub ((ha.mul_left (2 * s)).mul hb)

theorem q2_modEq {n r s a b a' b' : Int} (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    q2 r s a b ≡ q2 r s a' b' [ZMOD n] := by
  unfold q2
  exact (((ha.mul ha).sub (hb.mul hb)).mul_left s).add ((ha.mul_left (2 * r)).mul hb)

theorem h32 : (0 : Nat) < 32 := by norm_num

theorem gAB_res {a b : Int} (h : ¬((2 : Int) ∣ a ∧ (2 : Int) ∣ b)) :
    gAB (res 32 a) (res 32 b) = false := by
  have ea : res 32 a % 2 = 0 ↔ (2 : Int) ∣ a := by simpa using res_dvd (p := 2) h32 (by norm_num) a
  have eb : res 32 b % 2 = 0 ↔ (2 : Int) ∣ b := by simpa using res_dvd (p := 2) h32 (by norm_num) b
  unfold gAB
  cases h1 : (res 32 a % 2 == 0) <;> cases h2 : (res 32 b % 2 == 0) <;>
    simp only [Bool.and_true, Bool.and_false]
  simp only [beq_iff_eq] at h1 h2
  exact absurd ⟨ea.mp h1, eb.mp h2⟩ h

theorem tupleBad_of_caseCheck {t c1 c2 c3 d1 d2 d3 : Int} {KM : List (Nat × Nat)}
    {LJ : List (Int × Nat)} (h : caseCheck t c1 c2 c3 d1 d2 d3 KM LJ = true) {a b M e : Nat}
    (ha : a < 32) (hb : b < 32) (hM : M < 32) (he : e < 32) :
    (gAB a b || gM t a b M || restC t c1 c2 c3 d1 d2 d3 KM LJ a b M e) = true := by
  have h1 := allBelow_spec (allBelow_spec h a ha) b hb
  beta_reduce at h1
  cases hg : gAB a b
  · rw [hg, Bool.false_or] at h1
    have h2 := allBelow_spec h1 M hM
    beta_reduce at h2
    cases hm : gM t a b M
    · rw [hm, Bool.false_or] at h2
      have h3 := allBelow_spec h2 e he
      beta_reduce at h3
      simp [h3]
    · simp
  · simp

theorem no_tuple {t c1 c2 c3 d1 d2 d3 : Int} {KM : List (Nat × Nat)} {LJ : List (Int × Nat)}
    (hc : caseCheck t c1 c2 c3 d1 d2 d3 KM LJ = true) {a b M e : Int}
    (hab : ¬((2 : Int) ∣ a ∧ (2 : Int) ∣ b)) (hMe : ¬((2 : Int) ∣ M ∧ (2 : Int) ∣ e))
    (h1 : t * M * M = q1 7 8 a b) (h2 : 2 * t * e * e = q2 7 8 a b)
    (hK : ∃ p ∈ KM, bit p.1 (res 32 (c1 * M + c2 * a + c3 * b)) = true ∧
      bit p.2 (res 32 (d1 * M + d2 * a + d3 * b)) = true)
    (hL : ∃ p ∈ LJ, bit p.2 (res 32 (p.1 * (M + e)) * 32 + res 32 (p.1 * e)) = true) : False := by
  have hT := tupleBad_of_caseCheck hc (res_lt h32 a) (res_lt h32 b) (res_lt h32 M) (res_lt h32 e)
  have ha := res_modEq h32 a
  have hb := res_modEq h32 b
  have hM := res_modEq h32 M
  have he := res_modEq h32 e
  have hgM : gM t (res 32 a) (res 32 b) (res 32 M) = false := by
    unfold gM
    rw [res_eq_of_modEq (((hM.mul_left t).mul hM).sub (q1_modEq ha hb)), h1, sub_self]
    decide
  have hgE : (res 32 (2 * t * ((res 32 e : Nat) : Int) * ((res 32 e : Nat) : Int) -
      q2 7 8 ((res 32 a : Nat) : Int) ((res 32 b : Nat) : Int)) != 0) = false := by
    rw [res_eq_of_modEq (((he.mul_left (2 * t)).mul he).sub (q2_modEq ha hb)), h2, sub_self]
    decide
  have hKK : (KM.any fun p => bit p.1 (res 32 (c1 * ((res 32 M : Nat) : Int) +
      c2 * ((res 32 a : Nat) : Int) + c3 * ((res 32 b : Nat) : Int))) &&
      bit p.2 (res 32 (d1 * ((res 32 M : Nat) : Int) + d2 * ((res 32 a : Nat) : Int) +
        d3 * ((res 32 b : Nat) : Int)))) = true := by
    rw [res_eq_of_modEq (((hM.mul_left c1).add (ha.mul_left c2)).add (hb.mul_left c3)),
      res_eq_of_modEq (((hM.mul_left d1).add (ha.mul_left d2)).add (hb.mul_left d3))]
    obtain ⟨p, hp, hp1, hp2⟩ := hK
    exact List.any_eq_true.mpr ⟨p, hp, by simp [hp1, hp2]⟩
  have hLL : (LJ.any fun p => bit p.2 (res 32 (p.1 * (((res 32 M : Nat) : Int) +
      ((res 32 e : Nat) : Int))) * 32 + res 32 (p.1 * ((res 32 e : Nat) : Int)))) = true := by
    obtain ⟨p, hp, hp1⟩ := hL
    refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
    rw [res_eq_of_modEq ((hM.add he).mul_left p.1), res_eq_of_modEq (he.mul_left p.1)]
    exact hp1
  unfold restC at hT
  rw [gAB_res hab, gAB_res hMe, hgM, hgE, hKK, hLL] at hT
  exact absurd hT (by decide)

theorem km_of_ok {c : Int} {KK : List (Int × Nat × Nat)} (h : kmOk c KK = true) {k : Int}
    {m : Nat × Nat} (hm : (k, m) ∈ KK) {T S u v : Int} (hT : T = k * u * u)
    (hS : S = c * k * v * v) : bit m.1 (res 32 T) = true ∧ bit m.2 (res 32 S) = true := by
  have h1 := List.all_eq_true.mp h _ hm
  have hu := allBelow_spec h1 (res 32 u) (res_lt h32 u)
  have hv := allBelow_spec h1 (res 32 v) (res_lt h32 v)
  beta_reduce at hu hv
  simp only [Bool.and_eq_true] at hu hv
  have eu := res_modEq h32 u
  have ev := res_modEq h32 v
  constructor
  · rw [hT, ← res_eq_of_modEq ((eu.mul_left k).mul eu)]
    exact hu.1
  · rw [hS, ← res_eq_of_modEq ((ev.mul_left (c * k)).mul ev)]
    exact hv.2

theorem lj_of_ok {LL : List (Int × Int × Int × Nat)} (h : ljOk LL = true) {t1 r s : Int} {m : Nat}
    (hm : (t1, r, s, m) ∈ LL) {X Y a1 b1 : Int} (hab : ¬((2 : Int) ∣ a1 ∧ (2 : Int) ∣ b1))
    (h1 : t1 * X = q1 r s a1 b1) (h2 : t1 * Y = q2 r s a1 b1) :
    bit m (res 32 (t1 * X) * 32 + res 32 (t1 * Y)) = true := by
  have hq := allBelow_spec (allBelow_spec (List.all_eq_true.mp h _ hm) (res 32 a1)
    (res_lt h32 a1)) (res 32 b1) (res_lt h32 b1)
  beta_reduce at hq
  rw [gAB_res hab, Bool.false_or] at hq
  have ea := res_modEq h32 a1
  have eb := res_modEq h32 b1
  rw [h1, h2, ← res_eq_of_modEq (q1_modEq ea eb), ← res_eq_of_modEq (q2_modEq ea eb)]
  exact hq

/-! ## The class of `A = (M + e)² + e²`

`113·A·B = N²` with `B = (M − e)² + e²`, and `8` is a combination of `A` and `B`, so `A = δ·w²` with
`δ ∈ {1, 2, 113, 226}`. -/

theorem coprime_of_odd' {F G : ℤ} {k : ℕ} (hF : Odd F) (h : ∃ x y : ℤ, x * F + y * G = 2 ^ k) :
    IsCoprime F G := by
  obtain ⟨x, y, hxy⟩ := h
  have h2 : IsCoprime F 2 := by
    obtain ⟨m, hm⟩ := hF
    exact ⟨1, -m, by rw [hm]; ring⟩
  obtain ⟨a, b, hab⟩ := h2.pow_right (n := k)
  exact ⟨a + b * x, b * y, by linear_combination hab + b * hxy⟩

theorem prime113 : Prime (113 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem sq_of_pos' {P Q N : ℤ} (hc : IsCoprime P Q) (hP : 0 < P) (h : N * N = P * Q) :
    ∃ w : ℤ, P = w * w := by
  obtain ⟨w, hw | hw⟩ :=
    Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) (by rw [← h]; ring)
  · exact ⟨w, by rw [hw]; ring⟩
  · exfalso
    nlinarith [sq_nonneg w]

/-- From `N² = 113·A·B` with `A, B` coprime and `A > 0`: `A = w²` or `A = 113·w²`. -/
theorem class_113 {A B N : ℤ} (hA : 0 < A) (hc : IsCoprime A B) (h : N * N = 113 * (A * B)) :
    ∃ w : ℤ, A = w * w ∨ A = 113 * (w * w) := by
  by_cases h113 : (113 : ℤ) ∣ A
  · obtain ⟨A1, rfl⟩ := h113
    have hN : (113 : ℤ) ∣ N :=
      prime113.dvd_of_dvd_pow (n := 2) ⟨113 * (A1 * B), by rw [sq, h]; ring⟩
    obtain ⟨N1, rfl⟩ := hN
    have h1 : N1 * N1 = A1 * B :=
      mul_left_cancel₀ (show (113 * 113 : ℤ) ≠ 0 by norm_num) (by linear_combination h)
    obtain ⟨w, hw⟩ := sq_of_pos' hc.of_mul_left_right (by linarith) h1
    exact ⟨w, Or.inr (by rw [hw])⟩
  · have h1 : IsCoprime A 113 := ((Prime.coprime_iff_not_dvd prime113).mpr h113).symm
    obtain ⟨w, hw⟩ := sq_of_pos' (h1.mul_right hc) hA
      (show N * N = A * (113 * B) by linear_combination h)
    exact ⟨w, Or.inl hw⟩

theorem A_class {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 113 * (M * M * (M * M)) + 452 * (e * e * (e * e))) :
    ∃ δ w : ℤ, (δ = 1 ∨ δ = 2 ∨ δ = 113 ∨ δ = 226) ∧
      (M + e) * (M + e) + e * e = δ * (w * w) := by
  set A := (M + e) * (M + e) + e * e with hAdef
  set B := (M - e) * (M - e) + e * e with hBdef
  have hAB : N * N = 113 * (A * B) := by rw [hN, hAdef, hBdef]; ring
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
      ⟨226 * ((2 * k * k + 2 * k * e + e * e) * (2 * k * k - 2 * k * e + e * e)),
        by rw [sq, hAB, hA2, hB2]; ring⟩
    obtain ⟨N', hN'⟩ := hN2
    have h' : N' * N' = 113 * ((2 * k * k + 2 * k * e + e * e) * (2 * k * k - 2 * k * e + e * e)) :=
      mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) (by
        rw [hN', hA2, hB2] at hAB; linear_combination hAB)
    obtain ⟨w, hw | hw⟩ := class_113 (by linarith) hc h'
    · exact ⟨2, w, by norm_num, by rw [hA2, hw]⟩
    · exact ⟨226, w, by norm_num, by rw [hA2, hw]; ring⟩
  · -- `M` odd, so `A` odd
    have hAo : Odd A := ⟨2 * k * k + 2 * k + (2 * k + 1) * e + e * e, by rw [hAdef, hk]; ring⟩
    obtain ⟨w, hw | hw⟩ := class_113 hA0 (coprime_of_odd' hAo ⟨_, _, h8⟩) hAB
    · exact ⟨1, w, by norm_num, by rw [hw]; ring⟩
    · exact ⟨113, w, by norm_num, hw⟩


/-! ## Step 2: the cover -/

/-- `(t₁, r, s)` for the four classes `δ` and every `t₁ ∣ 2δ` (same order as `LL113`). -/
def T113 : List (Int × Int × Int) :=
  [(1, 1, 0), (-1, 1, 0), (2, 1, 0), (-2, 1, 0), (1, 1, 1), (-1, 1, 1), (2, 1, 1), (-2, 1, 1), (4, 1, 1), (-4, 1, 1), (1, 7, 8), (-1, 7, 8), (2, 7, 8), (-2, 7, 8), (113, 7, 8), (-113, 7, 8), (226, 7, 8), (-226, 7, 8), (1, 15, 1), (-1, 15, 1), (2, 15, 1), (-2, 15, 1), (4, 15, 1), (-4, 15, 1), (113, 15, 1), (-113, 15, 1), (226, 15, 1), (-226, 15, 1), (452, 15, 1), (-452, 15, 1)]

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

theorem cover {M e δ w : ℤ} (hMe : IsCoprime M e) (hδ : δ = 1 ∨ δ = 2 ∨ δ = 113 ∨ δ = 226)
    (hA : (M + e) * (M + e) + e * e = δ * (w * w)) :
    ∃ t1 r s a1 b1 : ℤ, (t1, r, s) ∈ T113 ∧ ¬((2 : ℤ) ∣ a1 ∧ (2 : ℤ) ∣ b1) ∧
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
      p2_cover_rs (M := M) (e := e) (w := w) (r := 7) (s := 8) hMe (by norm_num) (by linear_combination hA)
    obtain ⟨htd', hte⟩ := divisor_cases (k := 226) (by have := htd; norm_num at this ⊢; exact this)
      (by norm_num)
    rw [show Nat.divisors 226 = {1, 2, 113, 226} from by decide +kernel] at htd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at htd'
    refine ⟨t1, 7, 8, a1, b1, ?_, hab, h1, h2⟩
    rcases htd' with hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;> rcases hte with rfl | rfl <;>
      decide
  · obtain ⟨t1, a1, b1, -, htd, hab, h1, h2⟩ :=
      p2_cover_rs (M := M) (e := e) (w := w) (r := 15) (s := 1) hMe (by norm_num) (by linear_combination hA)
    obtain ⟨htd', hte⟩ := divisor_cases (k := 452) (by have := htd; norm_num at this ⊢; exact this)
      (by norm_num)
    rw [show Nat.divisors 452 = {1, 2, 4, 113, 226, 452} from by decide +kernel] at htd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at htd'
    refine ⟨t1, 15, 1, a1, b1, ?_, hab, h1, h2⟩
    rcases htd' with hy | hy | hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;> rcases hte with rfl | rfl <;>
      decide

/-! ## Step 3: the square class of the tangent -/

def KL : List ℤ := [1, -1, 2, -2, 113, -113, 226, -226]

theorem p3_prime113 : Prime (113 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- `p·κ = κ'·w²` for `p ∈ {2, 113}`. -/
theorem p3_red_ok (p k : ℤ) (hp : p = 2 ∨ p = 113) (hk : k ∈ KL) :
    ∃ k' w : ℤ, k' ∈ KL ∧ p * k = k' * w * w := by
  simp only [KL, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hp with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (refine ⟨1, 2, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨-1, 2, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨2, 1, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨-2, 1, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨113, 1, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨-113, 1, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨226, 1, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨-226, 1, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨113, 2, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨-113, 2, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨1, 113, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨-1, 113, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨2, 113, ?_, ?_⟩ <;> norm_num [KL] <;> done)
  | (refine ⟨-2, 113, ?_, ?_⟩ <;> norm_num [KL] <;> done)

/-- A prime dividing `T` and `S` divides `R` (`c` is squarefree). -/
theorem p3_dvdR {c T S R : ℤ} {p : ℕ} (hc : c = 1 ∨ c = 113) (hp : p.Prime) (hT : (p : ℤ) ∣ T)
    (hS : (p : ℤ) ∣ S) (h : T * S = c * (R * R)) : (p : ℤ) ∣ R := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_contra hR
  have h1 : IsCoprime (p : ℤ) R := (Prime.coprime_iff_not_dvd hpZ).mpr hR
  have hcR : IsCoprime ((p : ℤ) * p) (R * R) := (h1.mul_left h1).mul_right (h1.mul_left h1)
  have hd : (p : ℤ) * p ∣ c := hcR.dvd_of_dvd_mul_right (by rw [← h]; exact mul_dvd_mul hT hS)
  rcases hc with rfl | rfl
  · exact hpZ.not_isUnit (isUnit_of_mul_isUnit_left (isUnit_of_dvd_one hd))
  · have h113 : (p : ℤ) ∣ ((113 : ℕ) : ℤ) := (dvd_mul_right _ _).trans hd
    have hp113 : p = 113 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (Int.natCast_dvd_natCast.mp h113)
    subst hp113
    have := Int.le_of_dvd (by norm_num) hd
    norm_num at this

/-- Not coprime: a common prime factor. -/
theorem p3_common {T S : ℤ} (h : ¬IsCoprime T S) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ T ∧ (p : ℤ) ∣ S := by
  rw [Int.isCoprime_iff_gcd_eq_one] at h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have hpd' : (p : ℤ) ∣ (Int.gcd T S : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  exact ⟨p, hp, hpd'.trans (Int.gcd_dvd_left T S), hpd'.trans (Int.gcd_dvd_right T S)⟩

/-- The coprime case. -/
theorem p3_base {c T S R : ℤ} (hc : c = 1 ∨ c = 113) (hT : T ≠ 0) (hcop : IsCoprime T S)
    (h : T * S = c * (R * R)) :
    ∃ κ u v : ℤ, κ ∈ KL ∧ T = κ * u * u ∧ (c = 1 → S = κ * v * v) := by
  rcases hc with rfl | rfl
  · obtain ⟨x, hx⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hcop)
      (show T * S = R ^ 2 by rw [h]; ring)
    obtain ⟨y, hy⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hcop.symm)
      (show S * T = R ^ 2 by rw [mul_comm, h]; ring)
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hT
      rcases hx with hx | hx <;> rw [hx] <;> ring
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ⟨1, x, y, by simp [KL], by rw [hx]; ring, fun _ => by rw [hy]; ring⟩
    · have hxy : (x * y) * (x * y) = 0 := by
        rw [hx, hy] at h
        nlinarith [mul_self_nonneg (x * y), mul_self_nonneg R]
      have hy0 : y = 0 := (mul_eq_zero.mp (mul_self_eq_zero.mp hxy)).resolve_left hx0
      exact ⟨1, x, 0, by simp [KL], by rw [hx]; ring, fun _ => by rw [hy, hy0]; ring⟩
    · have hxy : (x * y) * (x * y) = 0 := by
        rw [hx, hy] at h
        nlinarith [mul_self_nonneg (x * y), mul_self_nonneg R]
      have hy0 : y = 0 := (mul_eq_zero.mp (mul_self_eq_zero.mp hxy)).resolve_left hx0
      exact ⟨-1, x, 0, by simp [KL], by rw [hx]; ring, fun _ => by rw [hy, hy0]; ring⟩
    · exact ⟨-1, x, y, by simp [KL], by rw [hx]; ring, fun _ => by rw [hy]; ring⟩
  · rcases p3_prime113.dvd_or_dvd (show (113 : ℤ) ∣ T * S from ⟨R * R, h⟩) with
      ⟨T1, hT1⟩ | ⟨S1, hS1⟩
    · have h1 : T1 * S = R ^ 2 := mul_left_cancel₀ (show (113 : ℤ) ≠ 0 by norm_num) (by
        rw [hT1] at h; linear_combination h)
      have hc1 : IsCoprime T1 S := by rw [hT1] at hcop; exact hcop.of_mul_left_right
      obtain ⟨x, hx | hx⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc1) h1
      · exact ⟨113, x, 0, by simp [KL], by rw [hT1, hx]; ring, fun h => by norm_num at h⟩
      · exact ⟨-113, x, 0, by simp [KL], by rw [hT1, hx]; ring, fun h => by norm_num at h⟩
    · have h1 : T * S1 = R ^ 2 := mul_left_cancel₀ (show (113 : ℤ) ≠ 0 by norm_num) (by
        rw [hS1] at h; linear_combination h)
      have hc1 : IsCoprime T S1 := by rw [hS1] at hcop; exact hcop.of_mul_right_right
      obtain ⟨x, hx | hx⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc1) h1
      · exact ⟨1, x, 0, by simp [KL], by rw [hx]; ring, fun h => by norm_num at h⟩
      · exact ⟨-1, x, 0, by simp [KL], by rw [hx]; ring, fun h => by norm_num at h⟩

/-- Descent on `|T|`. -/
theorem p3_desc {c : ℤ} (hc : c = 1 ∨ c = 113) : ∀ (n : ℕ) (T S R : ℤ), T.natAbs = n →
    T ≠ 0 → T * S = c * (R * R) →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ T → (p : ℤ) ∣ S → (p : ℤ) ∣ R → p = 2 ∨ p = 113) →
    ∃ κ u v : ℤ, κ ∈ KL ∧ T = κ * u * u ∧ (c = 1 → S = κ * v * v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T S R hn hT h hP
  by_cases hcop : IsCoprime T S
  · exact p3_base hc hT hcop h
  · obtain ⟨p, hp, hpT, hpS⟩ := p3_common hcop
    have hpR := p3_dvdR hc hp hpT hpS h
    have hp2 := hP p hp hpT hpS hpR
    obtain ⟨T', rfl⟩ := hpT
    obtain ⟨S', rfl⟩ := hpS
    obtain ⟨R', rfl⟩ := hpR
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h' : T' * S' = c * (R' * R') :=
      mul_left_cancel₀ (mul_ne_zero hp0 hp0) (by linear_combination h)
    have hT' : T' ≠ 0 := by rintro rfl; simp at hT
    have hlt : T'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have := hp.two_le
      have := Int.natAbs_pos.mpr hT'
      nlinarith
    obtain ⟨κ, u, v, hκ, hu, hv⟩ := ih _ hlt T' S' R' rfl hT' h'
      (fun q hq h1 h2 h3 => hP q hq (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
        (dvd_mul_of_dvd_right h3 _))
    obtain ⟨κ', w, hκ', hw⟩ := p3_red_ok (p : ℤ) κ (by rcases hp2 with rfl | rfl <;> norm_num) hκ
    refine ⟨κ', w * u, w * v, hκ', ?_, fun h1 => ?_⟩
    · rw [hu]; linear_combination u * u * hw
    · rw [hv h1]; linear_combination v * v * hw

/-- A prime dividing `D·a` and `D·b`, with `a, b` coprime, divides `D`. -/
theorem p3_det {a b D : ℤ} {p : ℕ} (hab : IsCoprime a b) (ha : (p : ℤ) ∣ D * a)
    (hb : (p : ℤ) ∣ D * b) : (p : ℤ) ∣ D := by
  obtain ⟨u, v, huv⟩ := hab
  have : D = u * (D * a) + v * (D * b) := by linear_combination (-D) * huv
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

theorem TA_m1 {a b M e : ℤ} (hab : IsCoprime a b) (h1 : -1 * M * M = q1 7 8 a b)
    (h2 : 2 * -1 * e * e = q2 7 8 a b) :
    ∃ κ u : ℤ, κ ∈ KL ∧ -8 * M + 115 * a + -309 * b = κ * u * u := by
  unfold q1 at h1
  unfold q2 at h2
  have hTS : (-8 * M + 115 * a + -309 * b) * (8 * M + 115 * a + -309 * b) =
      113 * ((-11 * a + 29 * b) * (-11 * a + 29 * b)) := by linear_combination 64 * h1
  by_cases hT : -8 * M + 115 * a + -309 * b = 0
  · exfalso
    have hR : -11 * a + 29 * b = 0 := by
      rw [hT, zero_mul] at hTS
      exact mul_self_eq_zero.mp (by linarith)
    have hq : 1682 * (e * e) + 10226 * (a * a) = 0 := by
      linear_combination (-841) * h2 + (-318 * a + 232 * b) * hR
    have ha0 : a = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg e, mul_self_nonneg a])
    have hb0 : b = 0 := by rw [ha0] at hR; linarith
    rw [ha0, hb0] at hab
    exact not_isCoprime_zero_zero hab
  · obtain ⟨κ, u, -, hκ, hu, -⟩ := p3_desc (c := 113) (Or.inr rfl) _ _ _ _ rfl hT hTS
      (fun p hp hpT hpS hpR => by
        have ha : (p : ℤ) ∣ 1024 * a := by
          rw [show 1024 * a = -232 * (-8 * M + 115 * a + -309 * b) +
              -232 * (8 * M + 115 * a + -309 * b) + -4944 * (-11 * a + 29 * b) by ring]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_right hpT _) (dvd_mul_of_dvd_right hpS _))
            (dvd_mul_of_dvd_right hpR _)
        have hb : (p : ℤ) ∣ 1024 * b := by
          rw [show 1024 * b = -88 * (-8 * M + 115 * a + -309 * b) +
              -88 * (8 * M + 115 * a + -309 * b) + -1840 * (-11 * a + 29 * b) by ring]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_right hpT _) (dvd_mul_of_dvd_right hpS _))
            (dvd_mul_of_dvd_right hpR _)
        have hd : (p : ℤ) ∣ ((2 ^ 10 : ℕ) : ℤ) := by
          have := p3_det hab ha hb
          norm_num
          exact this
        exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hd))))
    exact ⟨κ, u, hκ, hu⟩

theorem TA_m113 {a b M e : ℤ} (hab : IsCoprime a b) (h1 : -113 * M * M = q1 7 8 a b)
    (h2 : 2 * -113 * e * e = q2 7 8 a b) :
    ∃ κ u v : ℤ, κ ∈ KL ∧ -13 * M + -1 * a + -4 * b = κ * u * u ∧
      -91 * M + 7 * a + -44 * b = 1 * κ * v * v := by
  unfold q1 at h1
  unfold q2 at h2
  have hTS : (-13 * M + -1 * a + -4 * b) * (-91 * M + 7 * a + -44 * b) =
      1 * ((-36 * M + -13 * b) * (-36 * M + -13 * b)) := by linear_combination h1
  by_cases hT : -13 * M + -1 * a + -4 * b = 0
  · exfalso
    have hR : -36 * M + -13 * b = 0 := by
      rw [hT, zero_mul] at hTS
      exact mul_self_eq_zero.mp (by linarith)
    have hq : 18306 * (e * e) + 452 * (b * b) = 0 := by
      linear_combination (-81) * h2 + (36 * (18 * a + 44 * b)) * hT + (-13 * (18 * a + 44 * b)) * hR
    have hb0 : b = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg e, mul_self_nonneg b])
    have hM0 : M = 0 := by rw [hb0] at hR; linarith
    have ha0 : a = 0 := by rw [hb0, hM0] at hT; linarith
    rw [ha0, hb0] at hab
    exact not_isCoprime_zero_zero hab
  · obtain ⟨κ, u, v, hκ, hu, hv⟩ := p3_desc (c := 1) (Or.inl rfl) _ _ _ _ rfl hT hTS
      (fun p hp hpT hpS hpR => by
        have ha : (p : ℤ) ∣ -226 * a := by
          rw [show -226 * a = 401 * (-13 * M + -1 * a + -4 * b) +
              25 * (-91 * M + 7 * a + -44 * b) + -208 * (-36 * M + -13 * b) by ring]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_right hpT _) (dvd_mul_of_dvd_right hpS _))
            (dvd_mul_of_dvd_right hpR _)
        have hb : (p : ℤ) ∣ -226 * b := by
          rw [show -226 * b = 252 * (-13 * M + -1 * a + -4 * b) +
              36 * (-91 * M + 7 * a + -44 * b) + -182 * (-36 * M + -13 * b) by ring]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_right hpT _) (dvd_mul_of_dvd_right hpS _))
            (dvd_mul_of_dvd_right hpR _)
        have hd : (p : ℤ) ∣ ((2 * 113 : ℕ) : ℤ) := by
          have := (p3_det hab ha hb).neg_right
          norm_num at this ⊢
          exact this
        rcases (Nat.Prime.dvd_mul hp).mp (Int.natCast_dvd_natCast.mp hd) with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
    exact ⟨κ, u, v, hκ, hu, by rw [hv rfl]; ring⟩

/-! ## Step 4: from the 16 cases of `reduce` to two -/

theorem p4_q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem p4_q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring

/-- n = 113, d = 113, G = 1, t = 2: no points modulo 2^2. -/
theorem p4_case_113_113_G1_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 1 * q1 7 8 a b) (h2 : 4 * (e * e) = 1 * q2 7 8 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 4) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 113, d = 113, G = 1, t = -2: no points modulo 2^2. -/
theorem p4_case_113_113_G1_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 1 * q1 7 8 a b) (h2 : (-4) * (e * e) = 1 * q2 7 8 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 4) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 113, d = 113, G = 1, t = 226: no points modulo 2^2. -/
theorem p4_case_113_113_G1_t226 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 226 * (M * M) = 1 * q1 7 8 a b) (h2 : 452 * (e * e) = 1 * q2 7 8 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 4) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 113, d = 113, G = 1, t = -226: no points modulo 2^2. -/
theorem p4_case_113_113_G1_tm226 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-226) * (M * M) = 1 * q1 7 8 a b) (h2 : (-452) * (e * e) = 1 * q2 7 8 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 4) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 113, d = 113, G = 2, t = 1: no points modulo 2^2. -/
theorem p4_case_113_113_G2_t1 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 1 * (M * M) = 2 * q1 7 8 a b) (h2 : 2 * (e * e) = 2 * q2 7 8 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 2) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 113, d = 113, G = 2, t = -1: no points modulo 2^2. -/
theorem p4_case_113_113_G2_tm1 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-1) * (M * M) = 2 * q1 7 8 a b) (h2 : (-2) * (e * e) = 2 * q2 7 8 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 8) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 113, d = 113, G = 2, t = 113: no points modulo 2^2. -/
theorem p4_case_113_113_G2_t113 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 113 * (M * M) = 2 * q1 7 8 a b) (h2 : 226 * (e * e) = 2 * q2 7 8 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 2) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 113, d = 113, G = 2, t = -113: no points modulo 2^2. -/
theorem p4_case_113_113_G2_tm113 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-113) * (M * M) = 2 * q1 7 8 a b) (h2 : (-226) * (e * e) = 2 * q2 7 8 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 8) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

theorem reduce113 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 113 * (M * M * (M * M)) + 452 * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 7 8 a b ∧ 2 * -1 * e * e = q2 7 8 a b) ∨
       (-113 * M * M = q1 7 8 a b ∧ 2 * -113 * e * e = q2 7 8 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 7) (s := 8) (m := 2) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 2) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 226)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 2 = {1, 2} from by decide +kernel] at hGd
  rw [show Nat.divisors 226 = {1, 2, 113, 226} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
  · exact ⟨b, -a, hab.symm.neg_right, Or.inl ⟨mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num)
      (by rw [p4_q1_rot]; linear_combination -h1),
      mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩
  · exact ⟨a, b, hab, Or.inl ⟨mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by linear_combination h1),
      mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)⟩⟩
  · exact (p4_case_113_113_G1_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_113_113_G1_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inr ⟨mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num)
      (by rw [p4_q1_rot]; linear_combination -h1),
      mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩
  · exact ⟨a, b, hab, Or.inr ⟨mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by linear_combination h1),
      mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)⟩⟩
  · exact (p4_case_113_113_G1_t226 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_113_113_G1_tm226 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_113_113_G2_t1 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_113_113_G2_tm1 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inl ⟨mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      (by rw [p4_q1_rot]; linear_combination -h1),
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩
  · exact ⟨a, b, hab, Or.inl ⟨mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination h1),
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)⟩⟩
  · exact (p4_case_113_113_G2_t113 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (p4_case_113_113_G2_tm113 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inr ⟨mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      (by rw [p4_q1_rot]; linear_combination -h1),
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩
  · exact ⟨a, b, hab, Or.inr ⟨mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination h1),
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)⟩⟩

/-! ## Data (written by `gen_class113.py`) -/

/-- `(κ, mask of κ·w², mask of c·κ·w²)` for `t = -1` (no condition on `S`, `c = 0`). -/
def KKm1 : List (Int × Nat × Nat) :=
  [(1, 33751571, 4294967295), (-1, 2424406145, 4294967295), (2, 262405, 4294967295), (-2, 1090535425, 4294967295), (113, 33751571, 4294967295), (-113, 2424406145, 4294967295), (226, 262405, 4294967295), (-226, 1090535425, 4294967295)]

/-- `(κ, mask of κ·w², mask of κ·w²)` for `t = -113` (`c = 1`). -/
def KKm113 : List (Int × Nat × Nat) :=
  [(1, 33751571, 33751571), (-1, 2424406145, 2424406145), (2, 262405, 262405), (-2, 1090535425, 1090535425), (113, 33751571, 33751571), (-113, 2424406145, 2424406145), (226, 262405, 262405), (-226, 1090535425, 1090535425)]

/-- `(t₁, r, s, mask of the pairs (q1, q2))` for the four classes `δ` and every `t₁ ∣ 2δ`. -/
def LL113 : List (Int × Int × Int × Nat) :=
  [(1, 1, 0, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-1, 1, 0, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (2, 1, 0, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-2, 1, 0, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (1, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (-1, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (2, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (-2, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (4, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (-4, 1, 1, 90237145572081380530278518672674176654996398185863359081006263360263954054789434971983551338538820181653187009389284168028949024258990928680176633148670178092311209890001727385896885073863488426325739812567175303717210374941408300483964641498908696320358997387032626305428022291602389922213433020878990344192), (1, 7, 8, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-1, 7, 8, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (2, 7, 8, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-2, 7, 8, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (113, 7, 8, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-113, 7, 8, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (226, 7, 8, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (-226, 7, 8, 704977699781865827296635200001766593862215028685443394241413309098707624326865251228635713367681809646243450063195733286716528020726943513015643082579182479143995245182317538918551058779004065929574386105653142414673236700779915688881829330134015681504272609416724418672099879070920239584146861350512246788), (1, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-1, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (2, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-2, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (4, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-4, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (113, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-113, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (226, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-226, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (452, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072), (-452, 15, 1, 1409955410027842562648483617873696819801594713989598627612808546049660351802048925020336610280965485224230096306058999021129644071572308439500019076616167140084281904539404921597228877287865250103196585682824395933887065713694389473678796532888006561663192911779361021373426934043745291728780738819702915072)]

theorem kmOk_m1 : kmOk 0 KKm1 = true := by decide +kernel
theorem kmOk_m113 : kmOk 1 KKm113 = true := by decide +kernel
theorem ljOk_113 : ljOk LL113 = true := by decide +kernel

theorem check_m1 : caseCheck (-1) (-8) 115 (-309) 0 0 0 (KKm1.map (·.2))
    (LL113.map fun q => (q.1, q.2.2.2)) = true := by decide +kernel
theorem check_m113 : caseCheck (-113) (-13) (-1) (-4) (-91) 7 (-44) (KKm113.map (·.2))
    (LL113.map fun q => (q.1, q.2.2.2)) = true := by decide +kernel

/-! ## Assembly: the quartic of the class `d = 113` has no point -/

theorem T113_eq : T113 = LL113.map (fun q => (q.1, q.2.1, q.2.2.1)) := by decide +kernel
theorem KL_eq_m1 : KL = KKm1.map (·.1) := by decide +kernel
theorem KL_eq_m113 : KL = KKm113.map (·.1) := by decide +kernel

theorem even_of_coprime {x y : ℤ} (h : IsCoprime x y) : ¬((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) := by
  simpa using not_both_dvd Nat.prime_two h

/-- **The class `d = 113`.** `N² = 113·M⁴ + 452·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart113_d113 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 113 * (M * M * (M * M)) + 452 * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, hcase⟩ := reduce113 hMe hN
  obtain ⟨δ, w, hδ, hA⟩ := A_class hMe hN
  obtain ⟨t1, r, s, a1, b1, hT, hab1, h1', h2'⟩ := cover hMe hδ hA
  rw [T113_eq, List.mem_map] at hT
  obtain ⟨⟨t1', r', s', m⟩, hq, hq'⟩ := hT
  simp only [Prod.mk.injEq] at hq'
  obtain ⟨e1, e2, e3⟩ := hq'
  subst e1 e2 e3
  have hL : ∃ p ∈ LL113.map (fun q => (q.1, q.2.2.2)),
      bit p.2 (res 32 (p.1 * (M + e)) * 32 + res 32 (p.1 * e)) = true := by
    refine ⟨_, List.mem_map.mpr ⟨_, hq, rfl⟩, ?_⟩
    exact lj_of_ok ljOk_113 hq hab1 h1' h2'
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨κ, u, hκ, hTu⟩ := TA_m1 hab h1 h2
    rw [KL_eq_m1, List.mem_map] at hκ
    obtain ⟨⟨κ', mm⟩, hk, hk2⟩ := hκ
    simp only at hk2
    subst hk2
    have hb := km_of_ok kmOk_m1 hk hTu
      (show (0 : ℤ) * M + 0 * a + 0 * b = 0 * κ' * 0 * 0 by ring)
    exact no_tuple check_m1 (even_of_coprime hab) (even_of_coprime hMe) h1 h2
      ⟨mm, List.mem_map.mpr ⟨_, hk, rfl⟩, hb.1, hb.2⟩ hL
  · obtain ⟨κ, u, v, hκ, hTu, hSv⟩ := TA_m113 hab h1 h2
    rw [KL_eq_m113, List.mem_map] at hκ
    obtain ⟨⟨κ', mm⟩, hk, hk2⟩ := hκ
    simp only at hk2
    subst hk2
    have hb := km_of_ok kmOk_m113 hk hTu hSv
    exact no_tuple check_m113 (even_of_coprime hab) (even_of_coprime hMe) h1 h2
      ⟨mm, List.mem_map.mpr ⟨_, hk, rfl⟩, hb.1, hb.2⟩ hL



end CongruentNumberCurves.RankV2.Class113
