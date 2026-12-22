import CongruentNumberCurves.RankV2.ExactRank2379

open CongruentNumberCurves.RankV2.ExactRank2379 CongruentNumberCurves.RankV2.SecondDescent

namespace T82b

/-- The two coordinates of the conic `x² − 2y² = c z²` through `(x0, y0)`: `(x0 + y0√2)(a + b√2)²`. -/
def QX (x0 y0 a b : ℤ) : ℤ := x0 * (a * a + 2 * (b * b)) + 4 * y0 * (a * b)
def QY (x0 y0 a b : ℤ) : ℤ := y0 * (a * a + 2 * (b * b)) + 2 * x0 * (a * b)

/-- A binary quadratic form. -/
def form (A B C a b : ℤ) : ℤ := A * (a * a) + B * (a * b) + C * (b * b)

theorem QX_scale (x0 y0 g a b : ℤ) : QX x0 y0 (g * a) (g * b) = g * g * QX x0 y0 a b := by
  unfold QX; ring

theorem QY_scale (x0 y0 g a b : ℤ) : QY x0 y0 (g * a) (g * b) = g * g * QY x0 y0 a b := by
  unfold QY; ring

/-- **Parametrization of `N² = c (X² − 2Y²)`**, `c = x0² − 2y0²`: the point is `(QX : QY)` for coprime `a, b`. -/
theorem param82 {x0 y0 X Y N : ℤ} (hc0 : x0 * x0 - 2 * (y0 * y0) ≠ 0)
    (hc : N * N = (x0 * x0 - 2 * (y0 * y0)) * (X * X - 2 * (Y * Y))) (hXY : ¬(X = 0 ∧ Y = 0)) :
    ∃ a b : ℤ, IsCoprime a b ∧ X * QY x0 y0 a b = Y * QX x0 y0 a b := by
  have key : ∀ N' : ℤ, N' * N' = (x0 * x0 - 2 * (y0 * y0)) * (X * X - 2 * (Y * Y)) →
      X * QY x0 y0 (X * x0 - 2 * Y * y0 + N') (Y * x0 - X * y0) =
        Y * QX x0 y0 (X * x0 - 2 * Y * y0 + N') (Y * x0 - X * y0) := by
    intro N' h
    unfold QX QY
    linear_combination (X * y0 - Y * x0) * h
  have hc' : (-N) * (-N) = (x0 * x0 - 2 * (y0 * y0)) * (X * X - 2 * (Y * Y)) := by
    linear_combination hc
  obtain ⟨N', hN', hne⟩ : ∃ N' : ℤ, N' * N' = (x0 * x0 - 2 * (y0 * y0)) * (X * X - 2 * (Y * Y)) ∧
      ¬(X * x0 - 2 * Y * y0 + N' = 0 ∧ Y * x0 - X * y0 = 0) := by
    by_cases h0 : X * x0 - 2 * Y * y0 + N = 0 ∧ Y * x0 - X * y0 = 0
    · refine ⟨-N, hc', ?_⟩
      rintro ⟨h1, -⟩
      have hA : X * x0 - 2 * Y * y0 = 0 := by linarith [h0.1]
      have hB := h0.2
      apply hXY
      have hX : (x0 * x0 - 2 * (y0 * y0)) * X = 0 := by linear_combination x0 * hA + 2 * y0 * hB
      have hY : (x0 * x0 - 2 * (y0 * y0)) * Y = 0 := by linear_combination y0 * hA + x0 * hB
      exact ⟨(mul_eq_zero.mp hX).resolve_left hc0, (mul_eq_zero.mp hY).resolve_left hc0⟩
    · exact ⟨N, hc, h0⟩
  have hk := key N' hN'
  generalize X * x0 - 2 * Y * y0 + N' = A at hk hne
  generalize Y * x0 - X * y0 = B at hk hne
  have hpos : 0 < Int.gcd A B := Int.gcd_pos_iff.mpr (by tauto)
  obtain ⟨g, a, b, hg, hab, hA, hB⟩ := Int.exists_gcd_one' hpos
  refine ⟨a, b, Int.isCoprime_iff_gcd_eq_one.mpr hab, ?_⟩
  have hg0 : (g : Int) ≠ 0 := by exact_mod_cast hg.ne'
  have hg' : ((g : Int) * g) ≠ 0 := mul_ne_zero hg0 hg0
  rw [hA, hB, mul_comm a, mul_comm b, QX_scale, QY_scale] at hk
  apply mul_left_cancel₀ hg'
  linear_combination hk

/-- **The descent.** From `N² = c ((M² + k e²)² − 2 (j e²)²)`: `t M² = j QX − k QY` and `t e² = QY`. -/
theorem descent82 {x0 y0 j k M e N : ℤ} (hc0 : x0 * x0 - 2 * (y0 * y0) ≠ 0) (hk : 0 < k)
    (hMe : IsCoprime M e)
    (h : N * N = (x0 * x0 - 2 * (y0 * y0)) *
      ((M * M + k * (e * e)) * (M * M + k * (e * e)) - 2 * ((j * (e * e)) * (j * (e * e))))) :
    ∃ a b t : ℤ, IsCoprime a b ∧ t * (M * M) = j * QX x0 y0 a b - k * QY x0 y0 a b ∧
      t * (e * e) = QY x0 y0 a b := by
  have hXY : ¬(M * M + k * (e * e) = 0 ∧ j * (e * e) = 0) := by
    rintro ⟨h0, -⟩
    have hM : M * M = 0 := by nlinarith [mul_self_nonneg M, mul_self_nonneg e]
    have he : e * e = 0 := by nlinarith [mul_self_nonneg M, mul_self_nonneg e]
    rw [mul_self_eq_zero.mp hM, mul_self_eq_zero.mp he] at hMe
    exact not_isCoprime_zero_zero hMe
  obtain ⟨a, b, hab, hk'⟩ := param82 hc0 h hXY
  have hrel : M * M * QY x0 y0 a b = e * e * (j * QX x0 y0 a b - k * QY x0 y0 a b) := by
    linear_combination hk'
  obtain ⟨u, v, huv⟩ := (hMe.mul_left hMe).mul_right (hMe.mul_left hMe)
  refine ⟨a, b, u * (j * QX x0 y0 a b - k * QY x0 y0 a b) + v * QY x0 y0 a b, hab, ?_, ?_⟩
  · linear_combination (j * QX x0 y0 a b - k * QY x0 y0 a b) * huv + v * hrel
  · linear_combination QY x0 y0 a b * huv - u * hrel

/-- `t` divides `656 = 2⁴ · 41`, by two resultant identities. -/
theorem tdvd82 {a b t R Q M e u1 v1 u2 v2 K1 K2 : ℤ} (hab : IsCoprime a b) (h1 : t * (M * M) = R)
    (h2 : t * (e * e) = Q) (i1 : u1 * R + v1 * Q = K1 * a ^ 3) (i2 : u2 * R + v2 * Q = K2 * b ^ 3)
    (hK1 : K1 ∣ 656) (hK2 : K2 ∣ 656) : t ∣ 656 := by
  have hR : t ∣ R := ⟨M * M, h1.symm⟩
  have hQ : t ∣ Q := ⟨e * e, h2.symm⟩
  have ha : t ∣ 656 * a ^ 3 := by
    have : t ∣ K1 * a ^ 3 := by
      rw [← i1]; exact dvd_add (dvd_mul_of_dvd_right hR _) (dvd_mul_of_dvd_right hQ _)
    exact this.trans (mul_dvd_mul_right hK1 _)
  have hb : t ∣ 656 * b ^ 3 := by
    have : t ∣ K2 * b ^ 3 := by
      rw [← i2]; exact dvd_add (dvd_mul_of_dvd_right hR _) (dvd_mul_of_dvd_right hQ _)
    exact this.trans (mul_dvd_mul_right hK2 _)
  obtain ⟨α, β, hαβ⟩ := hab.pow (m := 3) (n := 3)
  have h656 : (656 : ℤ) = α * (656 * a ^ 3) + β * (656 * b ^ 3) := by linear_combination -656 * hαβ
  rw [h656]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

theorem pow_split (q : ℤ) (i : ℕ) : q ^ i = q ^ (i / 2) * q ^ (i / 2) * q ^ (i % 2) := by
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- A divisor of 656 is a square times one of `±1, ±2, ±41, ±82`. -/
theorem split82 {t : ℤ} (h : t ∣ 656) : ∃ s T : ℤ, t = s * s * T ∧
    (T = 1 ∨ T = 2 ∨ T = 41 ∨ T = 82 ∨ T = -1 ∨ T = -2 ∨ T = -41 ∨ T = -82) := by
  have hn : t.natAbs ∣ 2 ^ 4 * 41 ^ 1 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  obtain ⟨y, z, hy, hz, hyz⟩ := Nat.dvd_mul.mp hn
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 41)).mp hz
  have habs : (t.natAbs : ℤ) = (2 ^ (i / 2) * 41 ^ (k / 2)) * (2 ^ (i / 2) * 41 ^ (k / 2)) *
      (2 ^ (i % 2) * 41 ^ (k % 2)) := by
    rw [← hyz]
    push_cast
    rw [pow_split 2 i, pow_split 41 k]
    ring
  have hT : (2 : ℤ) ^ (i % 2) * 41 ^ (k % 2) = 1 ∨ (2 : ℤ) ^ (i % 2) * 41 ^ (k % 2) = 2 ∨
      (2 : ℤ) ^ (i % 2) * 41 ^ (k % 2) = 41 ∨ (2 : ℤ) ^ (i % 2) * 41 ^ (k % 2) = 82 := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hi, hk]
  rcases Int.natAbs_eq t with ht | ht
  · refine ⟨2 ^ (i / 2) * 41 ^ (k / 2), 2 ^ (i % 2) * 41 ^ (k % 2), by rw [ht, habs], ?_⟩
    rcases hT with h | h | h | h <;> simp [h]
  · refine ⟨2 ^ (i / 2) * 41 ^ (k / 2), -(2 ^ (i % 2) * 41 ^ (k % 2)), by rw [ht, habs]; ring, ?_⟩
    rcases hT with h | h | h | h <;> simp [h]

/-! ## The local checks -/

/-- The set `S` contains every `T u²` modulo `P`. -/
def maskOk (P : ℕ) (T : ℤ) (S : ℕ) : Bool := allBelow P (fun u => bit S (res P (T * ((u : ℤ) * u))))

/-- No pair of residues, not both divisible by `p`, puts both forms in `S`. -/
def localCheck (P p : ℕ) (A1 B1 C1 A2 B2 C2 : ℤ) (S : ℕ) : Bool :=
  allBelow P (fun i => allBelow P (fun j =>
    (i % p == 0 && j % p == 0) ||
      !(bit S (res P (form A1 B1 C1 i j)) && bit S (res P (form A2 B2 C2 i j)))))

theorem form_modEq {P : ℕ} {A B C a b a' b' : ℤ} (ha : a ≡ a' [ZMOD P]) (hb : b ≡ b' [ZMOD P]) :
    form A B C a b ≡ form A B C a' b' [ZMOD P] := by
  unfold form
  exact (((ha.mul ha).mul_left A).add ((ha.mul hb).mul_left B)).add ((hb.mul hb).mul_left C)

theorem noLocal82 {P p : ℕ} {T A1 B1 C1 A2 B2 C2 : ℤ} {S : ℕ} (hP : 0 < P) (hpP : p ∣ P)
    (hS : maskOk P T S = true) (hc : localCheck P p A1 B1 C1 A2 B2 C2 S = true)
    {a b U V : ℤ} (hab : ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b))
    (h1 : T * (U * U) = form A1 B1 C1 a b) (h2 : T * (V * V) = form A2 B2 C2 a b) : False := by
  unfold maskOk at hS
  unfold localCheck at hc
  have hU := res_modEq hP U
  have hV := res_modEq hP V
  have ha := res_modEq hP a
  have hb := res_modEq hP b
  have e1 : res P (T * (((res P U : ℕ) : ℤ) * (res P U : ℕ))) =
      res P (form A1 B1 C1 (res P a) (res P b)) := by
    apply res_eq_of_modEq
    calc T * (((res P U : ℕ) : ℤ) * (res P U : ℕ)) ≡ T * (U * U) [ZMOD P] := (hU.mul hU).mul_left T
      _ = form A1 B1 C1 a b := h1
      _ ≡ form A1 B1 C1 (res P a) (res P b) [ZMOD P] := form_modEq ha.symm hb.symm
  have e2 : res P (T * (((res P V : ℕ) : ℤ) * (res P V : ℕ))) =
      res P (form A2 B2 C2 (res P a) (res P b)) := by
    apply res_eq_of_modEq
    calc T * (((res P V : ℕ) : ℤ) * (res P V : ℕ)) ≡ T * (V * V) [ZMOD P] := (hV.mul hV).mul_left T
      _ = form A2 B2 C2 a b := h2
      _ ≡ form A2 B2 C2 (res P a) (res P b) [ZMOD P] := form_modEq ha.symm hb.symm
  have b1 : bit S (res P (form A1 B1 C1 (res P a) (res P b))) = true := by
    have h := allBelow_spec hS (res P U) (res_lt hP U)
    have h' : bit S (res P (T * (((res P U : ℕ) : ℤ) * (res P U : ℕ)))) = true := h
    rwa [e1] at h'
  have b2 : bit S (res P (form A2 B2 C2 (res P a) (res P b))) = true := by
    have h := allBelow_spec hS (res P V) (res_lt hP V)
    have h' : bit S (res P (T * (((res P V : ℕ) : ℤ) * (res P V : ℕ)))) = true := h
    rwa [e2] at h'
  have hcc : ((res P a % p == 0 && res P b % p == 0) ||
      !(bit S (res P (form A1 B1 C1 (res P a) (res P b))) &&
        bit S (res P (form A2 B2 C2 (res P a) (res P b))))) = true :=
    allBelow_spec (allBelow_spec hc (res P a) (res_lt hP a)) (res P b) (res_lt hP b)
  rw [b1, b2] at hcc
  simp only [Bool.and_true, Bool.not_true, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hcc
  exact hab ⟨(res_dvd hP hpP a).mp hcc.1, (res_dvd hP hpP b).mp hcc.2⟩

theorem nonpos82 {T U R : ℤ} (hT : T < 0) (h : T * (U * U) = R) : R ≤ 0 := by
  rw [← h]; nlinarith [mul_self_nonneg U]

theorem not_both_even {a b : ℤ} (hab : IsCoprime a b) : ¬((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) := by
  rintro ⟨ha, hb⟩
  have hu := hab.isUnit_of_dvd' ha hb
  rw [Int.isUnit_iff] at hu
  omega

theorem real41 {a b : ℤ} (h1 : form 16 (-52) 32 a b ≤ 0) (h2 : form 2 14 4 a b ≤ 0) :
    a = 0 ∧ b = 0 := by
  unfold form at h1 h2
  have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg (a + b)]
  have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg (a + b)]
  exact ⟨mul_self_eq_zero.mp ha, mul_self_eq_zero.mp hb⟩

theorem real82 {a b : ℤ} (h1 : form 11 (-36) 22 a b ≤ 0) (h2 : form 3 20 6 a b ≤ 0) :
    a = 0 ∧ b = 0 := by
  unfold form at h1 h2
  have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg (a + b)]
  have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg (a + b)]
  exact ⟨mul_self_eq_zero.mp ha, mul_self_eq_zero.mp hb⟩

theorem mask1 : maskOk 64 1 144680414395695635 = true := by decide +kernel
theorem mask2 : maskOk 64 2 1125921381941509 = true := by decide +kernel
theorem mask41 : maskOk 64 41 144680414395695635 = true := by decide +kernel
theorem mask82 : maskOk 64 82 1125921381941509 = true := by decide +kernel
theorem chk41a : localCheck 64 2 16 (-52) 32 2 14 4 144680414395695635 = true := by decide +kernel
theorem chk41b : localCheck 64 2 16 (-52) 32 2 14 4 1125921381941509 = true := by decide +kernel
theorem chk82a : localCheck 64 2 11 (-36) 22 3 20 6 144680414395695635 = true := by decide +kernel
theorem chk82b : localCheck 64 2 11 (-36) 22 3 20 6 1125921381941509 = true := by decide +kernel

/-- **The class 41 on `y² = x³ + 492 x² + 6724 x`.** Its quartic has points everywhere locally; a second
descent through the conic `x² − 2y² = 41 z²` excludes it, modulo 64 and at the real place. -/
theorem no_quartB41 (M e N : ℤ) (hMe : IsCoprime M e) (h : N * N = quart 41 492 164 M e) : False := by
  obtain ⟨a, b, t, hab, h1, h2⟩ := descent82 (x0 := 7) (y0 := 2) (j := 4) (k := 6) (N := N)
    (by norm_num) (by norm_num) hMe (by rw [h]; unfold quart; ring)
  have hR : (4 : ℤ) * QX 7 2 a b - 6 * QY 7 2 a b = form 16 (-52) 32 a b := by unfold QX QY form; ring
  have hQ : QY 7 2 a b = form 2 14 4 a b := by unfold QY form; ring
  rw [hR] at h1
  rw [hQ] at h2
  have ht : t ∣ 656 := tdvd82 hab h1 h2 (u1 := 7 * a + 2 * b) (v1 := 26 * a - 16 * b) (K1 := 164)
    (u2 := a + 7 * b) (v2 := -8 * a + 26 * b) (K2 := 328) (by unfold form; ring) (by unfold form; ring)
    (by norm_num) (by norm_num)
  obtain ⟨s, T, rfl, hT⟩ := split82 ht
  have h1' : T * ((s * M) * (s * M)) = form 16 (-52) 32 a b := by rw [← h1]; ring
  have h2' : T * ((s * e) * (s * e)) = form 2 14 4 a b := by rw [← h2]; ring
  have h2ab := not_both_even hab
  have hab0 : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    exact h2ab ⟨dvd_zero _, dvd_zero _⟩
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noLocal82 (by norm_num) (by norm_num) mask1 chk41a h2ab h1' h2'
  · exact noLocal82 (by norm_num) (by norm_num) mask2 chk41b h2ab h1' h2'
  · exact noLocal82 (by norm_num) (by norm_num) mask41 chk41a h2ab h1' h2'
  · exact noLocal82 (by norm_num) (by norm_num) mask82 chk41b h2ab h1' h2'
  all_goals exact hab0 (real41 (nonpos82 (by norm_num) h1') (nonpos82 (by norm_num) h2'))

/-- **The class 82 on `y² = x³ + 492 x² + 6724 x`**, through the conic `x² − 2y² = 82 z²`. -/
theorem no_quartB82 (M e N : ℤ) (hMe : IsCoprime M e) (h : N * N = quart 82 492 82 M e) : False := by
  obtain ⟨a, b, t, hab, h1, h2⟩ := descent82 (x0 := 10) (y0 := 3) (j := 2) (k := 3) (N := N)
    (by norm_num) (by norm_num) hMe (by rw [h]; unfold quart; ring)
  have hR : (2 : ℤ) * QX 10 3 a b - 3 * QY 10 3 a b = form 11 (-36) 22 a b := by unfold QX QY form; ring
  have hQ : QY 10 3 a b = form 3 20 6 a b := by unfold QY form; ring
  rw [hR] at h1
  rw [hQ] at h2
  have ht : t ∣ 656 := tdvd82 hab h1 h2 (u1 := 10 * a + 3 * b) (v1 := 18 * a - 11 * b) (K1 := 164)
    (u2 := 3 * a + 20 * b) (v2 := -11 * a + 36 * b) (K2 := 656) (by unfold form; ring) (by unfold form; ring)
    (by norm_num) (by norm_num)
  obtain ⟨s, T, rfl, hT⟩ := split82 ht
  have h1' : T * ((s * M) * (s * M)) = form 11 (-36) 22 a b := by rw [← h1]; ring
  have h2' : T * ((s * e) * (s * e)) = form 3 20 6 a b := by rw [← h2]; ring
  have h2ab := not_both_even hab
  have hab0 : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    exact h2ab ⟨dvd_zero _, dvd_zero _⟩
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noLocal82 (by norm_num) (by norm_num) mask1 chk82a h2ab h1' h2'
  · exact noLocal82 (by norm_num) (by norm_num) mask2 chk82b h2ab h1' h2'
  · exact noLocal82 (by norm_num) (by norm_num) mask41 chk82a h2ab h1' h2'
  · exact noLocal82 (by norm_num) (by norm_num) mask82 chk82b h2ab h1' h2'
  all_goals exact hab0 (real82 (nonpos82 (by norm_num) h1') (nonpos82 (by norm_num) h2'))

end T82b

#print axioms T82b.no_quartB41
#print axioms T82b.no_quartB82
