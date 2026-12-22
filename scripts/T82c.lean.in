import CongruentNumberCurves.RankV2.ExactRank2379

open CongruentNumberCurves.RankV2.ExactRank2379

namespace T82c

theorem odd_sq8 {x : ℤ} (hx : Odd x) : ∃ j, x ^ 2 = 8 * j + 1 := by
  obtain ⟨k, rfl⟩ := hx
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨2 * j * j + j, by ring⟩
  · exact ⟨2 * j * j + 3 * j + 1, by ring⟩

theorem even_sq4 {x : ℤ} (hx : Even x) : ∃ j, x ^ 2 = 4 * j := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k * k, by ring⟩

theorem odd_of_sq {w : ℤ} (h : Odd (w ^ 2)) : Odd w := by
  rcases Int.even_or_odd w with hw | hw
  · exact absurd h (Int.not_odd_iff_even.mpr (by rw [sq]; exact hw.mul_right w))
  · exact hw

theorem coprime_of_combo {F G k : ℤ} (hk : IsCoprime F k) (h : ∃ x y : ℤ, x * F + y * G = k) :
    IsCoprime F G := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨a, b, hab⟩ := hk
  exact ⟨a + b * x, b * y, by linear_combination hab + b * hxy⟩

theorem coprime_two {F : ℤ} (hF : Odd F) : IsCoprime F 2 := by
  obtain ⟨m, hm⟩ := hF
  exact ⟨1, -m, by rw [hm]; ring⟩

theorem prime41 : Prime (41 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem coprime_41 {F : ℤ} (h41 : ¬ (41 : ℤ) ∣ F) : IsCoprime F 41 :=
  ((Prime.coprime_iff_not_dvd prime41).mpr h41).symm

theorem coprime_82 {F : ℤ} (hF : Odd F) (h41 : ¬ (41 : ℤ) ∣ F) : IsCoprime F 82 := by
  rw [show (82 : ℤ) = 2 * 41 by norm_num]
  exact (coprime_two hF).mul_right (coprime_41 h41)

/-- From `N² = P Q` with `P, Q` coprime and `P > 0`, `P` is a square. -/
theorem sq_of_pos {P Q N : ℤ} (hc : IsCoprime P Q) (hP : 0 < P) (h : N * N = P * Q) :
    ∃ w : ℤ, P = w ^ 2 := by
  obtain ⟨w, hw | hw⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) (by rw [← h]; ring)
  · exact ⟨w, hw⟩
  · exfalso
    nlinarith [sq_nonneg w]

theorem coprime_of_sq {a b : ℤ} (h : IsCoprime (a ^ 2) (b ^ 2)) : IsCoprime a b := by
  rw [sq, sq] at h
  exact h.of_mul_left_left.of_mul_right_left

theorem dvd41_of_sq {x : ℤ} (h : (41 : ℤ) ∣ x ^ 2) : (41 : ℤ) ∣ x := prime41.dvd_of_dvd_pow h

/-- `x² = 41 y²` forces `41 ∣ x`. -/
theorem dvd41_of_eq {x y : ℤ} (h : x ^ 2 = 41 * y ^ 2) : (41 : ℤ) ∣ x := dvd41_of_sq ⟨y ^ 2, h⟩

/-- Branch `M` even, `41 ∤ M` (class `d = 2`): with `M = 2m`, `2m² − 41e² = w²` and `41e² − m² = 2v²`. Then
`(m − w)(m + w) = 2v²` splits over `ℚ`, and the halves give a point on the quartic of the class 41 of
`y² = x³ + 492 x² + 6724 x`. -/
theorem branch2 {m e w v : ℤ} (hme : IsCoprime m e) (h41m : ¬ (41 : ℤ) ∣ m)
    (hw : 2 * m ^ 2 - 41 * e ^ 2 = w ^ 2) (hv : 41 * e ^ 2 - m ^ 2 = 2 * v ^ 2) (hwo : Odd w)
    (h41 : ∀ a b N : ℤ, IsCoprime a b → N * N = quart 41 492 164 a b → False) : False := by
  have hsum : w ^ 2 + 2 * v ^ 2 = m ^ 2 := by linear_combination -hw - hv
  obtain ⟨j, hj⟩ := odd_sq8 hwo
  obtain ⟨s, hs⟩ : Odd m := by
    rcases Int.even_or_odd m with hm | hm
    · exfalso
      obtain ⟨i, hi⟩ := even_sq4 hm
      rw [hi, hj] at hsum
      omega
    · exact hm
  obtain ⟨g, hg⟩ : Even v := by
    rcases Int.even_or_odd v with hv' | hv'
    · exact hv'
    · exfalso
      obtain ⟨l, hl⟩ := odd_sq8 hv'
      obtain ⟨i, hi⟩ := odd_sq8 (show Odd m from ⟨s, hs⟩)
      rw [hi, hj, hl] at hsum
      omega
  obtain ⟨q, hq⟩ := hwo
  obtain ⟨α, hα⟩ : ∃ α : ℤ, α = s - q := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = s + q + 1 := ⟨_, rfl⟩
  have hmab : m = α + β := by rw [hs, hα, hβ]; ring
  have hwab : w = β - α := by rw [hq, hα, hβ]; ring
  have h1 : m ^ 2 - w ^ 2 = 2 * v ^ 2 := by linear_combination -hsum
  have hαβ : α * β = 2 * g ^ 2 := by
    rw [hmab, hwab, hg] at h1
    exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) (by linear_combination h1)
  obtain ⟨a0, b0, hab0⟩ := hme.pow (m := 2) (n := 2)
  have hmw : IsCoprime m w := coprime_of_combo (coprime_41 h41m)
    ⟨(41 * a0 + 2 * b0) * m, -b0 * w, by linear_combination 41 * hab0 + b0 * hw⟩
  obtain ⟨x, y, hxy⟩ := hmw
  have hcop : IsCoprime α β := ⟨x - y, x + y, by rw [hmab, hwab] at hxy; linear_combination hxy⟩
  have h41e : 41 * e ^ 2 = α ^ 2 + 6 * (α * β) + β ^ 2 := by
    have h2 : 41 * e ^ 2 = m ^ 2 + 2 * v ^ 2 := by linear_combination hv
    rw [h2, hmab, hg]
    linear_combination -4 * hαβ
  have hw' : 2 * (α + β) ^ 2 - 41 * e ^ 2 = (β - α) ^ 2 := by rw [← hmab, ← hwab]; exact hw
  have hnz : α * β ≠ 0 := by
    intro h0
    apply h41m
    rcases mul_eq_zero.mp h0 with h | h
    · subst h
      exact dvd41_of_eq (y := e) (by rw [hmab]; linear_combination hw')
    · subst h
      exact dvd41_of_eq (y := e) (by rw [hmab]; linear_combination hw')
  have hq41 : ∀ a b : ℤ, quart 41 492 164 a b = 41 * ((a ^ 2) ^ 2 + 12 * (a ^ 2 * b ^ 2) + 4 * (b ^ 2) ^ 2) := by
    intro a b; unfold quart; ring
  rcases Int.even_or_odd β with ⟨b', hb'⟩ | ⟨r, hr⟩
  · have hab' : α * b' = g ^ 2 := by
      rw [hb'] at hαβ
      exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination hαβ)
    have hc' : IsCoprime α b' := by
      rw [hb', show b' + b' = 2 * b' by ring] at hcop
      exact hcop.of_mul_right_right
    rw [hb'] at h41e hnz
    obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc') (by rw [hab']) <;>
      obtain ⟨b, hb | hb⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc'.symm)
        (by rw [mul_comm, hab'])
    · refine h41 a b (41 * e) (coprime_of_sq (by rw [← ha, ← hb]; exact hc')) ?_
      rw [hq41, ← ha, ← hb]
      linear_combination 41 * h41e
    · exfalso
      have h0 : g ^ 2 + (a * b) ^ 2 = 0 := by rw [ha, hb] at hab'; linear_combination -hab'
      have : g ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (a * b)]) (sq_nonneg g)
      exact hnz (by linear_combination 2 * hab' + 2 * this)
    · exfalso
      have h0 : g ^ 2 + (a * b) ^ 2 = 0 := by rw [ha, hb] at hab'; linear_combination -hab'
      have : g ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (a * b)]) (sq_nonneg g)
      exact hnz (by linear_combination 2 * hab' + 2 * this)
    · refine h41 a b (41 * e) (coprime_of_sq (by
        have := hc'.neg_left.neg_right
        rw [ha, hb, neg_neg, neg_neg] at this
        exact this)) ?_
      rw [hq41, show a ^ 2 = -α by linarith, show b ^ 2 = -b' by linarith]
      linear_combination 41 * h41e
  · -- `β` odd, so `α` even
    obtain ⟨a', ha'⟩ : Even α := by
      have : Odd m := ⟨s, hs⟩
      rw [hmab, hr] at this
      rcases Int.even_or_odd α with h | h
      · exact h
      · exfalso
        obtain ⟨t, ht⟩ := h
        obtain ⟨u, hu⟩ := this
        omega
    have hab' : a' * β = g ^ 2 := by
      rw [ha'] at hαβ
      exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination hαβ)
    have hc' : IsCoprime a' β := by
      rw [ha', show a' + a' = 2 * a' by ring] at hcop
      exact hcop.of_mul_left_right
    rw [ha'] at h41e hnz
    obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc') (by rw [hab']) <;>
      obtain ⟨b, hb | hb⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc'.symm)
        (by rw [mul_comm, hab'])
    · refine h41 b a (41 * e) (coprime_of_sq (by rw [← ha, ← hb]; exact hc'.symm)) ?_
      rw [hq41, ← ha, ← hb]
      linear_combination 41 * h41e
    · exfalso
      have h0 : g ^ 2 + (a * b) ^ 2 = 0 := by rw [ha, hb] at hab'; linear_combination -hab'
      have : g ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (a * b)]) (sq_nonneg g)
      exact hnz (by linear_combination 2 * hab' + 2 * this)
    · exfalso
      have h0 : g ^ 2 + (a * b) ^ 2 = 0 := by rw [ha, hb] at hab'; linear_combination -hab'
      have : g ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (a * b)]) (sq_nonneg g)
      exact hnz (by linear_combination 2 * hab' + 2 * this)
    · refine h41 b a (41 * e) (coprime_of_sq (by
        have := hc'.symm.neg_left.neg_right
        rw [ha, hb, neg_neg, neg_neg] at this
        exact this)) ?_
      rw [hq41, show a ^ 2 = -a' by linarith, show b ^ 2 = -β by linarith]
      linear_combination 41 * h41e

/-- Branch `M` even, `41 ∣ M` (class `d = 82`): with `M = 82K`, `82K² − e² = w²` and `2e² − 82K² = v²`. Then
`(e − v)(e + v) = w²` splits over `ℚ`, and the factors give a point on the quartic of the class 82 of
`y² = x³ + 492 x² + 6724 x`. -/
theorem branch82 {K e w v : ℤ} (hKe : IsCoprime (82 * K) e) (he : Odd e)
    (hw : 82 * K ^ 2 - e ^ 2 = w ^ 2) (hv : 2 * e ^ 2 - 82 * K ^ 2 = v ^ 2) (hwpos : 0 < w ^ 2)
    (h82 : ∀ a b N : ℤ, IsCoprime a b → N * N = quart 82 492 82 a b → False) : False := by
  obtain ⟨a0, b0, hab0⟩ := hKe.pow (m := 2) (n := 2)
  have hev : IsCoprime e v := ⟨(164 * a0 + b0) * e, -(82 * a0) * v, by linear_combination hab0 + 82 * a0 * hv⟩
  obtain ⟨g, hg⟩ : Even v := by
    rcases Int.even_or_odd v with h | h
    · exact h
    · exfalso
      obtain ⟨l, hl⟩ := odd_sq8 h
      rw [hl] at hv
      omega
  obtain ⟨r, hr⟩ := he
  obtain ⟨x, y, hxy⟩ := hev
  have hc : IsCoprime (e - v) (e + v) :=
    coprime_of_combo (coprime_two ⟨r - g, by rw [hr, hg]; ring⟩) ⟨x - y, x + y, by linear_combination 2 * hxy⟩
  have hprod : (e - v) * (e + v) = w ^ 2 := by linear_combination hw + hv
  have hq82 : ∀ a b : ℤ, quart 82 492 82 a b = 82 * ((a ^ 2) ^ 2 + 6 * (a ^ 2 * b ^ 2) + (b ^ 2) ^ 2) := by
    intro a b; unfold quart; ring
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) hprod <;>
    obtain ⟨b, hb | hb⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc.symm)
      (by rw [mul_comm]; exact hprod)
  · refine h82 a b (164 * K) (coprime_of_sq (by rw [← ha, ← hb]; exact hc)) ?_
    rw [hq82, ← ha, ← hb]
    linear_combination (-328) * hv
  · exfalso
    have h0 : w ^ 2 + (a * b) ^ 2 = 0 := by rw [ha, hb] at hprod; linear_combination -hprod
    linarith [sq_nonneg (a * b)]
  · exfalso
    have h0 : w ^ 2 + (a * b) ^ 2 = 0 := by rw [ha, hb] at hprod; linear_combination -hprod
    linarith [sq_nonneg (a * b)]
  · refine h82 a b (164 * K) (coprime_of_sq (by
      have := hc.neg_left.neg_right
      rw [ha, hb, neg_neg, neg_neg] at this
      exact this)) ?_
    rw [hq82, show a ^ 2 = -(e - v) by linarith, show b ^ 2 = -(e + v) by linarith]
    linear_combination (-328) * hv

/-- **The class −1 on `y² = x³ + 246 x² + 13448 x`.** Its quartic `N² = −M⁴ + 246 M² e² − 13448 e⁴` is
`(M² − 82e²)(164e² − M²)`. Both factors are positive, and coprime up to 2 and 41. By the parity of `M` and by
whether 41 divides it: for `M` odd a congruence modulo 8 fails; for `M` even the factors give a point on the
quartic of the class 41 (if `41 ∤ M`) or of the class 82 (if `41 ∣ M`) of `y² = x³ + 492 x² + 6724 x`. -/
theorem reduceA (M e N : ℤ) (hMe : IsCoprime M e) (h : N * N = quart (-1) 246 (-13448) M e)
    (h41 : ∀ a b N : ℤ, IsCoprime a b → N * N = quart 41 492 164 a b → False)
    (h82 : ∀ a b N : ℤ, IsCoprime a b → N * N = quart 82 492 82 a b → False) : False := by
  have hPQ : N * N = (M ^ 2 - 82 * e ^ 2) * (164 * e ^ 2 - M ^ 2) := by rw [h]; unfold quart; ring
  obtain ⟨a0, b0, hab0⟩ := hMe.pow (m := 2) (n := 2)
  have hpar : Even M → Odd e := by
    rintro ⟨m, hm⟩
    rcases Int.even_or_odd e with ⟨t, ht⟩ | ho
    · exfalso
      obtain ⟨u, v, huv⟩ := hMe
      have : (2 : ℤ) ∣ 1 := ⟨u * m + v * t, by rw [← huv, hm, ht]; ring⟩
      norm_num at this
    · exact ho
  have h41e : (41 : ℤ) ∣ M → ¬ (41 : ℤ) ∣ e := by
    rintro ⟨m, hm⟩ ⟨t, ht⟩
    obtain ⟨u, v, huv⟩ := hMe
    have : (41 : ℤ) ∣ 1 := ⟨u * m + v * t, by rw [← huv, hm, ht]; ring⟩
    norm_num at this
  have hP0 : M ^ 2 - 82 * e ^ 2 ≠ 0 := by
    intro h0
    rcases Int.even_or_odd M with hM | hM
    · obtain ⟨i, hi⟩ := even_sq4 hM
      obtain ⟨j, hj⟩ := odd_sq8 (hpar hM)
      rw [hi, hj] at h0
      omega
    · obtain ⟨i, hi⟩ := odd_sq8 hM
      rcases Int.even_or_odd e with he | he
      · obtain ⟨j, hj⟩ := even_sq4 he
        rw [hi, hj] at h0
        omega
      · obtain ⟨j, hj⟩ := odd_sq8 he
        rw [hi, hj] at h0
        omega
  have hQ0 : 164 * e ^ 2 - M ^ 2 ≠ 0 := by
    intro h0
    have hM : (41 : ℤ) ∣ M := dvd41_of_sq ⟨4 * e ^ 2, by linear_combination -h0⟩
    apply h41e hM
    obtain ⟨k, hk⟩ := hM
    have h4 : 4 * e ^ 2 = 41 * k ^ 2 := by
      rw [hk] at h0
      exact mul_left_cancel₀ (show (41 : ℤ) ≠ 0 by norm_num) (by linear_combination h0)
    rcases prime41.dvd_or_dvd (show (41 : ℤ) ∣ 4 * e ^ 2 from ⟨k ^ 2, h4⟩) with h | h
    · norm_num at h
    · exact dvd41_of_sq h
  have hN := mul_self_nonneg N
  have hPp : 0 < M ^ 2 - 82 * e ^ 2 := by
    rcases lt_or_gt_of_ne hP0 with hP | hP
    · rcases lt_or_gt_of_ne hQ0 with hQ | hQ
      · nlinarith [sq_nonneg e]
      · nlinarith [mul_neg_of_neg_of_pos hP hQ]
    · exact hP
  have hQp : 0 < 164 * e ^ 2 - M ^ 2 := by
    rcases lt_or_gt_of_ne hQ0 with hQ | hQ
    · nlinarith [mul_neg_of_pos_of_neg hPp hQ]
    · exact hQ
  rcases Int.even_or_odd M with ⟨m, hm⟩ | ⟨m, hm⟩
  · have he := hpar ⟨m, hm⟩
    obtain ⟨r, hr⟩ := he
    by_cases h41M : (41 : ℤ) ∣ M
    · -- `M = 82 K`: the class 82 of the other curve
      have h41m : (41 : ℤ) ∣ m := by
        rw [hm, show m + m = 2 * m by ring] at h41M
        rcases prime41.dvd_or_dvd h41M with h | h
        · norm_num at h
        · exact h
      obtain ⟨K, hK⟩ := h41m
      have hM : M = 82 * K := by rw [hm, hK]; ring
      have hPe : M ^ 2 - 82 * e ^ 2 = 82 * (82 * K ^ 2 - e ^ 2) := by rw [hM]; ring
      have hQe : 164 * e ^ 2 - M ^ 2 = 82 * (2 * e ^ 2 - 82 * K ^ 2) := by rw [hM]; ring
      have he41 : ¬ (41 : ℤ) ∣ e := h41e ⟨2 * K, by rw [hM]; ring⟩
      have hPo : Odd (82 * K ^ 2 - e ^ 2) := ⟨41 * K ^ 2 - 2 * r ^ 2 - 2 * r - 1, by rw [hr]; ring⟩
      have h41P : ¬ (41 : ℤ) ∣ 82 * K ^ 2 - e ^ 2 := by
        rintro ⟨k, hk⟩
        exact he41 (dvd41_of_sq ⟨2 * K ^ 2 - k, by linear_combination -hk⟩)
      have hc : IsCoprime (82 * K ^ 2 - e ^ 2) (2 * e ^ 2 - 82 * K ^ 2) :=
        coprime_of_combo (coprime_82 hPo h41P) ⟨13448 * a0 + 82 * b0, 6724 * a0 + 82 * b0, by
          rw [hM] at hab0; linear_combination 82 * hab0⟩
      -- `N = 82 N₂`
      rw [hPe, hQe] at hPQ
      have h41N : (41 : ℤ) ∣ N := by
        rcases prime41.dvd_or_dvd (show (41 : ℤ) ∣ N * N from
          ⟨164 * ((82 * K ^ 2 - e ^ 2) * (2 * e ^ 2 - 82 * K ^ 2)), by rw [hPQ]; ring⟩) with h | h <;> exact h
      obtain ⟨N1, hN1⟩ := h41N
      have hN1' : N1 * N1 = 4 * ((82 * K ^ 2 - e ^ 2) * (2 * e ^ 2 - 82 * K ^ 2)) := by
        rw [hN1] at hPQ
        exact mul_left_cancel₀ (show (1681 : ℤ) ≠ 0 by norm_num) (by linear_combination hPQ)
      have h2N : (2 : ℤ) ∣ N1 := by
        rcases Int.prime_two.dvd_or_dvd (show (2 : ℤ) ∣ N1 * N1 from
          ⟨2 * ((82 * K ^ 2 - e ^ 2) * (2 * e ^ 2 - 82 * K ^ 2)), by rw [hN1']; ring⟩) with h | h <;> exact h
      obtain ⟨N2, hN2⟩ := h2N
      have hN2' : N2 * N2 = (82 * K ^ 2 - e ^ 2) * (2 * e ^ 2 - 82 * K ^ 2) := by
        rw [hN2] at hN1'
        exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) (by linear_combination hN1')
      have hP'p : 0 < 82 * K ^ 2 - e ^ 2 := by rw [hPe] at hPp; linarith
      have hQ'p : 0 < 2 * e ^ 2 - 82 * K ^ 2 := by rw [hQe] at hQp; linarith
      obtain ⟨w, hw⟩ := sq_of_pos hc hP'p hN2'
      obtain ⟨v, hv⟩ := sq_of_pos hc.symm hQ'p (by rw [hN2']; ring)
      exact branch82 (K := K) (e := e) (w := w) (v := v) (by rw [← hM]; exact hMe) ⟨r, hr⟩ hw hv
        (by rw [← hw]; exact hP'p) h82
    · -- `M = 2m`, `41 ∤ m`: the class 41 of the other curve
      have h41m : ¬ (41 : ℤ) ∣ m := fun h => h41M (by rw [hm]; exact dvd_add h h)
      have hPe : M ^ 2 - 82 * e ^ 2 = 2 * (2 * m ^ 2 - 41 * e ^ 2) := by rw [hm]; ring
      have hQe : 164 * e ^ 2 - M ^ 2 = 4 * (41 * e ^ 2 - m ^ 2) := by rw [hm]; ring
      have hPo : Odd (2 * m ^ 2 - 41 * e ^ 2) := ⟨m ^ 2 - 82 * r ^ 2 - 82 * r - 21, by rw [hr]; ring⟩
      rw [hPe, hQe] at hPQ
      have h2N : (2 : ℤ) ∣ N := by
        rcases Int.prime_two.dvd_or_dvd (show (2 : ℤ) ∣ N * N from
          ⟨4 * ((2 * m ^ 2 - 41 * e ^ 2) * (41 * e ^ 2 - m ^ 2)), by rw [hPQ]; ring⟩) with h | h <;> exact h
      obtain ⟨N1, hN1⟩ := h2N
      have hN1' : N1 * N1 = 2 * ((2 * m ^ 2 - 41 * e ^ 2) * (41 * e ^ 2 - m ^ 2)) := by
        rw [hN1] at hPQ
        exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) (by linear_combination hPQ)
      have h2N1 : (2 : ℤ) ∣ N1 := by
        rcases Int.prime_two.dvd_or_dvd (show (2 : ℤ) ∣ N1 * N1 from
          ⟨(2 * m ^ 2 - 41 * e ^ 2) * (41 * e ^ 2 - m ^ 2), by rw [hN1']⟩) with h | h <;> exact h
      obtain ⟨N2, hN2⟩ := h2N1
      have hN2' : 2 * (N2 * N2) = (2 * m ^ 2 - 41 * e ^ 2) * (41 * e ^ 2 - m ^ 2) := by
        rw [hN2] at hN1'
        exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination hN1')
      have h2Q : (2 : ℤ) ∣ 41 * e ^ 2 - m ^ 2 := by
        rcases Int.prime_two.dvd_or_dvd (show (2 : ℤ) ∣ (2 * m ^ 2 - 41 * e ^ 2) * (41 * e ^ 2 - m ^ 2) from
          ⟨N2 * N2, hN2'.symm⟩) with h | h
        · exfalso
          obtain ⟨t, ht⟩ := h
          obtain ⟨u, hu⟩ := hPo
          omega
        · exact h
      obtain ⟨Q3, hQ3⟩ := h2Q
      have hN3 : N2 * N2 = (2 * m ^ 2 - 41 * e ^ 2) * Q3 := by
        rw [hQ3] at hN2'
        exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination hN2')
      have h41P : ¬ (41 : ℤ) ∣ 2 * m ^ 2 - 41 * e ^ 2 := by
        rintro ⟨k, hk⟩
        apply h41m
        rcases prime41.dvd_or_dvd (show (41 : ℤ) ∣ 2 * m ^ 2 from ⟨k + e ^ 2, by linear_combination hk⟩)
          with h | h
        · norm_num at h
        · exact dvd41_of_sq h
      have hc : IsCoprime (2 * m ^ 2 - 41 * e ^ 2) Q3 := coprime_of_combo (coprime_41 h41P)
        ⟨164 * a0 + b0, 328 * a0 + 4 * b0, by
          rw [hm] at hab0; linear_combination 41 * hab0 - (164 * a0 + 2 * b0) * hQ3⟩
      have hP'p : 0 < 2 * m ^ 2 - 41 * e ^ 2 := by rw [hPe] at hPp; linarith
      have hQ'p : 0 < Q3 := by rw [hQe, hQ3] at hQp; linarith
      obtain ⟨w, hw⟩ := sq_of_pos hc hP'p hN3
      obtain ⟨v, hv⟩ := sq_of_pos hc.symm hQ'p (by rw [hN3]; ring)
      have hme : IsCoprime m e := by
        have := hMe
        rw [hm, show m + m = 2 * m by ring] at this
        exact this.of_mul_left_right
      exact branch2 hme h41m hw (by rw [hQ3, hv]) (odd_of_sq (hw ▸ hPo)) h41
  · -- `M` odd: a congruence modulo 8 fails
    by_cases h41M : (41 : ℤ) ∣ M
    · obtain ⟨k, hk⟩ := h41M
      have he41 : ¬ (41 : ℤ) ∣ e := h41e ⟨k, hk⟩
      obtain ⟨t, ht⟩ : Odd k := by
        rcases Int.even_or_odd k with ⟨t, ht⟩ | h
        · exfalso
          rw [ht] at hk
          omega
        · exact h
      have hPe : M ^ 2 - 82 * e ^ 2 = 41 * (41 * k ^ 2 - 2 * e ^ 2) := by rw [hk]; ring
      have hQe : 164 * e ^ 2 - M ^ 2 = 41 * (4 * e ^ 2 - 41 * k ^ 2) := by rw [hk]; ring
      have hPo : Odd (41 * k ^ 2 - 2 * e ^ 2) := ⟨82 * t ^ 2 + 82 * t + 20 - e ^ 2, by rw [ht]; ring⟩
      have hQo : Odd (4 * e ^ 2 - 41 * k ^ 2) := ⟨2 * e ^ 2 - 82 * t ^ 2 - 82 * t - 21, by rw [ht]; ring⟩
      have h41P : ¬ (41 : ℤ) ∣ 41 * k ^ 2 - 2 * e ^ 2 := by
        rintro ⟨j, hj⟩
        apply he41
        rcases prime41.dvd_or_dvd (show (41 : ℤ) ∣ 2 * e ^ 2 from ⟨k ^ 2 - j, by linear_combination -hj⟩)
          with h | h
        · norm_num at h
        · exact dvd41_of_sq h
      have hc : IsCoprime (41 * k ^ 2 - 2 * e ^ 2) (4 * e ^ 2 - 41 * k ^ 2) :=
        coprime_of_combo (coprime_82 hPo h41P) ⟨6724 * a0 + 41 * b0, 3362 * a0 + 41 * b0, by
          rw [hk] at hab0; linear_combination 82 * hab0⟩
      rw [hPe, hQe] at hPQ
      have h41N : (41 : ℤ) ∣ N := by
        rcases prime41.dvd_or_dvd (show (41 : ℤ) ∣ N * N from
          ⟨41 * ((41 * k ^ 2 - 2 * e ^ 2) * (4 * e ^ 2 - 41 * k ^ 2)), by rw [hPQ]; ring⟩) with h | h <;> exact h
      obtain ⟨N1, hN1⟩ := h41N
      have hN1' : N1 * N1 = (41 * k ^ 2 - 2 * e ^ 2) * (4 * e ^ 2 - 41 * k ^ 2) := by
        rw [hN1] at hPQ
        exact mul_left_cancel₀ (show (1681 : ℤ) ≠ 0 by norm_num) (by linear_combination hPQ)
      have hQ'p : 0 < 4 * e ^ 2 - 41 * k ^ 2 := by rw [hQe] at hQp; linarith
      obtain ⟨v, hv⟩ := sq_of_pos hc.symm hQ'p (by rw [hN1']; ring)
      obtain ⟨i, hi⟩ := odd_sq8 (show Odd k from ⟨t, ht⟩)
      obtain ⟨l, hl⟩ := odd_sq8 (odd_of_sq (hv ▸ hQo))
      rcases Int.even_or_odd e with he' | he'
      · obtain ⟨j, hj⟩ := even_sq4 he'
        rw [hi, hj, hl] at hv
        omega
      · obtain ⟨j, hj⟩ := odd_sq8 he'
        rw [hi, hj, hl] at hv
        omega
    · have hPo : Odd (M ^ 2 - 82 * e ^ 2) := ⟨2 * m * m + 2 * m - 41 * e ^ 2, by rw [hm]; ring⟩
      have hQo : Odd (164 * e ^ 2 - M ^ 2) := ⟨82 * e ^ 2 - 2 * m * m - 2 * m - 1, by rw [hm]; ring⟩
      have h41P : ¬ (41 : ℤ) ∣ M ^ 2 - 82 * e ^ 2 := by
        rintro ⟨k, hk⟩
        exact h41M (dvd41_of_sq ⟨k + 2 * e ^ 2, by linear_combination hk⟩)
      have hc : IsCoprime (M ^ 2 - 82 * e ^ 2) (164 * e ^ 2 - M ^ 2) := coprime_of_combo (coprime_82 hPo h41P)
        ⟨164 * a0 + b0, 82 * a0 + b0, by linear_combination 82 * hab0⟩
      obtain ⟨w, hw⟩ := sq_of_pos hc hPp hPQ
      obtain ⟨v, hv⟩ := sq_of_pos hc.symm hQp (by rw [hPQ]; ring)
      have h3 : 2 * w ^ 2 + v ^ 2 = M ^ 2 := by rw [← hw, ← hv]; ring
      obtain ⟨i, hi⟩ := odd_sq8 (show Odd M from ⟨m, hm⟩)
      obtain ⟨j, hj⟩ := odd_sq8 (odd_of_sq (hw ▸ hPo))
      obtain ⟨l, hl⟩ := odd_sq8 (odd_of_sq (hv ▸ hQo))
      rw [hi, hj, hl] at h3
      omega

end T82c
