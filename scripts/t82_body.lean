
/-- Modulo 41: where `x² + 4x + 2` vanishes, `x² − 4x + 2` is `3` or `29`, not a square times `±1, ±2`. -/
theorem zmod41 (s : ZMod 41) (hs : s = 1 ∨ s = -1 ∨ s = 2 ∨ s = -2) :
    ∀ x y : ZMod 41, x ^ 2 + 4 * x + 2 = 0 → x ^ 2 - 4 * x + 2 ≠ s * y ^ 2 := by
  rcases hs with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The obstruction: `41 ∣ M² + 4Me + 2e²` and `M² − 4Me + 2e² = s·w²` with `s = ±1, ±2` is impossible. -/
theorem core {M e w s : ℤ} (hs : s = 1 ∨ s = -1 ∨ s = 2 ∨ s = -2) (hMe : IsCoprime M e)
    (hG : (41 : ℤ) ∣ M ^ 2 + 4 * M * e + 2 * e ^ 2) (hF : M ^ 2 - 4 * M * e + 2 * e ^ 2 = s * w ^ 2) :
    False := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  obtain ⟨u, v, huv⟩ := hMe
  have hG' : ((M ^ 2 + 4 * M * e + 2 * e ^ 2 : ℤ) : ZMod 41) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 41).mpr (by exact_mod_cast hG)
  have hF' := congrArg (fun z : ℤ => (z : ZMod 41)) hF
  have huv' := congrArg (fun z : ℤ => (z : ZMod 41)) huv
  push_cast at hG' hF' huv'
  by_cases he : (e : ZMod 41) = 0
  · rw [he] at hG' huv'
    have hM : (M : ZMod 41) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination hG')
    rw [hM] at huv'
    simp at huv'
  · obtain ⟨x, hx⟩ : ∃ x : ZMod 41, x = (M : ZMod 41) * (e : ZMod 41)⁻¹ := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ZMod 41, y = (w : ZMod 41) * (e : ZMod 41)⁻¹ := ⟨_, rfl⟩
    have hM : (M : ZMod 41) = x * e := by rw [hx, mul_assoc, inv_mul_cancel₀ he, mul_one]
    have hw : (w : ZMod 41) = y * e := by rw [hy, mul_assoc, inv_mul_cancel₀ he, mul_one]
    have he2 : (e : ZMod 41) ^ 2 ≠ 0 := pow_ne_zero 2 he
    have h1 : x ^ 2 + 4 * x + 2 = 0 := by
      have : (e : ZMod 41) ^ 2 * (x ^ 2 + 4 * x + 2) = 0 := by rw [hM] at hG'; linear_combination hG'
      exact (mul_eq_zero.mp this).resolve_left he2
    have h2 : x ^ 2 - 4 * x + 2 = (s : ZMod 41) * y ^ 2 := by
      have : (e : ZMod 41) ^ 2 * (x ^ 2 - 4 * x + 2 - (s : ZMod 41) * y ^ 2) = 0 := by
        rw [hM, hw] at hF'; linear_combination hF'
      linear_combination (mul_eq_zero.mp this).resolve_left he2
    have hs' : (s : ZMod 41) = 1 ∨ (s : ZMod 41) = -1 ∨ (s : ZMod 41) = 2 ∨ (s : ZMod 41) = -2 := by
      rcases hs with rfl | rfl | rfl | rfl <;> simp
    exact zmod41 _ hs' x y h1 h2

/-- Every common divisor of the two factors divides 16. -/
theorem bezout16 {M e : ℤ} (hMe : IsCoprime M e) :
    ∃ x y : ℤ, x * (M ^ 2 - 4 * M * e + 2 * e ^ 2) + y * (M ^ 2 + 4 * M * e + 2 * e ^ 2) = 2 ^ 4 := by
  obtain ⟨a, b, hab⟩ := hMe.pow (m := 3) (n := 3)
  exact ⟨4 * a * (2 * M + e) + b * (4 * e + M), 4 * a * (2 * M - e) + b * (4 * e - M),
    by linear_combination 16 * hab⟩

theorem coprime_of_odd {F G : ℤ} {k : ℕ} (hF : Odd F) (h : ∃ x y : ℤ, x * F + y * G = 2 ^ k) :
    IsCoprime F G := by
  obtain ⟨x, y, hxy⟩ := h
  have h2 : IsCoprime F 2 := by
    obtain ⟨m, hm⟩ := hF
    exact ⟨1, -m, by rw [hm]; ring⟩
  obtain ⟨a, b, hab⟩ := h2.pow_right (n := k)
  exact ⟨a + b * x, b * y, by linear_combination hab + b * hxy⟩

theorem sq_class {F g k : ℤ} (hc : IsCoprime F g) (h : k * k = F * g) : ∃ w : ℤ, F = w ^ 2 ∨ F = -w ^ 2 :=
  Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) (by rw [← h]; ring)

/-- The case `41 ∣ M² + 4Me + 2e²`. -/
theorem key41 (M e N : ℤ) (hMe : IsCoprime M e)
    (h : N * N = 41 * ((M ^ 2 - 4 * M * e + 2 * e ^ 2) * (M ^ 2 + 4 * M * e + 2 * e ^ 2)))
    (hG : (41 : ℤ) ∣ M ^ 2 + 4 * M * e + 2 * e ^ 2) : False := by
  have hp : Prime (41 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  obtain ⟨k, rfl⟩ : (41 : ℤ) ∣ N := hp.dvd_of_dvd_pow (n := 2) ⟨_, by rw [sq, h]⟩
  obtain ⟨g, hg⟩ := hG
  have hkg : k * k = (M ^ 2 - 4 * M * e + 2 * e ^ 2) * g := by
    apply mul_left_cancel₀ (show (41 * 41 : ℤ) ≠ 0 by norm_num)
    rw [hg] at h
    linear_combination h
  obtain ⟨x, y, hxy⟩ := bezout16 hMe
  rcases Int.even_or_odd M with ⟨m, hm⟩ | ⟨r, hr⟩
  · -- `M` even, so `e` odd, and both factors are twice an odd number and an integer
    obtain ⟨r, hr⟩ : Odd e := by
      rcases Int.even_or_odd e with ⟨t, ht⟩ | ho
      · exfalso
        obtain ⟨u, v, huv⟩ := hMe
        have : (2 : ℤ) ∣ 1 := ⟨u * m + v * t, by rw [← huv, hm, ht]; ring⟩
        norm_num at this
      · exact ho
    have hF2 : M ^ 2 - 4 * M * e + 2 * e ^ 2 = 2 * (2 * m ^ 2 - 4 * m * e + e ^ 2) := by rw [hm]; ring
    have hG2 : M ^ 2 + 4 * M * e + 2 * e ^ 2 = 2 * (2 * m ^ 2 + 4 * m * e + e ^ 2) := by rw [hm]; ring
    have hFo : Odd (2 * m ^ 2 - 4 * m * e + e ^ 2) :=
      ⟨m ^ 2 - 2 * m * (2 * r + 1) + 2 * r ^ 2 + 2 * r, by rw [hr]; ring⟩
    -- `g = 2 g'` and `G' = 41 g'`
    have hg' : 2 * m ^ 2 + 4 * m * e + e ^ 2 = 41 * (2 * m ^ 2 + 4 * m * e + e ^ 2 - 20 * g) := by
      linear_combination 20 * hG2 - 20 * hg
    have hgg : g = 2 * (2 * m ^ 2 + 4 * m * e + e ^ 2 - 20 * g) := by linear_combination hG2 - hg
    set F' := 2 * m ^ 2 - 4 * m * e + e ^ 2 with hF'
    set G' := 2 * m ^ 2 + 4 * m * e + e ^ 2 with hG'
    set g' := G' - 20 * g with hg'def
    have hk4 : k * k = 4 * (F' * g') := by rw [hkg, hF2, hgg]; ring
    rcases Int.even_or_odd k with ⟨k', hk'⟩ | ⟨k', hk'⟩
    · have hkk : k' * k' = F' * g' := by
        apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
        rw [hk'] at hk4
        linear_combination hk4
      have hcop : IsCoprime F' G' := coprime_of_odd (k := 3) hFo
        ⟨x, y, by
          apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
          rw [hF2, hG2] at hxy
          linear_combination hxy⟩
      have hcop' : IsCoprime F' g' := by
        rw [show G' = 41 * g' from hg'] at hcop
        exact hcop.of_mul_right_right
      obtain ⟨w, hw | hw⟩ := sq_class hcop' hkk
      · exact core (s := 2) (w := w) (by norm_num) hMe ⟨g, hg⟩ (by rw [hF2, hw])
      · exact core (s := -2) (w := w) (by norm_num) hMe ⟨g, hg⟩ (by rw [hF2, hw]; ring)
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨2 * (F' * g') - 2 * k' ^ 2 - 2 * k', by
        rw [hk'] at hk4
        linear_combination hk4⟩
      norm_num at this
  · -- `M` odd: the first factor is odd, and the two factors are coprime
    have hFo : Odd (M ^ 2 - 4 * M * e + 2 * e ^ 2) :=
      ⟨2 * r ^ 2 + 2 * r - 2 * (2 * r + 1) * e + e ^ 2, by rw [hr]; ring⟩
    have hcop := coprime_of_odd hFo ⟨x, y, hxy⟩
    rw [hg] at hcop
    obtain ⟨w, hw | hw⟩ := sq_class hcop.of_mul_right_right hkg
    · exact core (s := 1) (w := w) (by norm_num) hMe ⟨g, hg⟩ (by rw [hw]; ring)
    · exact core (s := -1) (w := w) (by norm_num) hMe ⟨g, hg⟩ (by rw [hw]; ring)

/-- **The class 41 on `y² = x³ − 492 x² + 6724 x`.** Its quartic `N² = 41 M⁴ − 492 M² e² + 164 e⁴` has
points everywhere locally, but it factors as `41 (M² − 4Me + 2e²)(M² + 4Me + 2e²)`, and the factors give
the contradiction modulo 41. -/
theorem no_quart41 (M e N : ℤ) (hMe : IsCoprime M e) (h : N * N = quart 41 (-492) 164 M e) : False := by
  have h' : N * N = 41 * ((M ^ 2 - 4 * M * e + 2 * e ^ 2) * (M ^ 2 + 4 * M * e + 2 * e ^ 2)) := by
    rw [h]; unfold quart; ring
  have hp : Prime (41 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h41 : (41 : ℤ) ∣ (M ^ 2 - 4 * M * e + 2 * e ^ 2) * (M ^ 2 + 4 * M * e + 2 * e ^ 2) := by
    obtain ⟨k, rfl⟩ : (41 : ℤ) ∣ N := hp.dvd_of_dvd_pow (n := 2) ⟨_, by rw [sq, h']⟩
    exact ⟨k * k, mul_left_cancel₀ (show (41 : ℤ) ≠ 0 by norm_num) (by linear_combination -h')⟩
  rcases hp.dvd_or_dvd h41 with hF | hG
  · exact key41 M (-e) N hMe.neg_right (by linear_combination h') (by convert hF using 1; ring)
  · exact key41 M e N hMe h' hG

