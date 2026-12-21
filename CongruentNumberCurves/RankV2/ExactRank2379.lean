/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.ExactRankSha

/-! # The exact rank for `n = 2379`: another 2-isogeny

With the 2-isogeny whose kernel is `(0, 0)` the local conditions leave the bound 4 for
`E_2379`. The translation `x ↦ x − n` takes `E_n` to `y² = x (x − n) (x − 2n)`, that is
`y² = x³ + a x² + b x` with `a = −3n`, `b = 2n²`, and the 2-isogeny with kernel `(0, 0)` there
gives the bound 2:

* on this side the image is the 16 positive classes of `2, 3, 13, 61`: the negative ones are
  excluded at the real place (`a ≤ 0 < b`) and each positive one is the class of a point;
* on the other side, `y² = x³ + 6n x² + n² x`, the image is trivial: a point in a class `c ≠ 1`
  would give a coprime solution of `N² = c M⁴ + 6n M² e² + (n²/c) e⁴`, and none exists modulo
  9, 16 or 169.

So the rank is `4 + 0 − 2 = 2`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.ExactRank2379

open RankCertificates CongruentNumberCurves.RankV2 CongruentNumberCurves.RankV2.ExactRankSha
open CongruentNumberCurves.RankV2.SecondDescent WeierstrassCurve

/-! ## Points of `y² = x³ + a x² + b x` -/

/-- The classes of the points of `y² = x³ + a x² + b x`. -/
theorem class_cases {a b : ℚ} (P : (twoTorsionModel a b).toAffine.Point) :
    twoIsogenyClass a b P = 1 ∨ twoIsogenyClass a b P = rationalSquareClass b ∨
      ∃ x y : ℚ, x ≠ 0 ∧ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x ∧
        twoIsogenyClass a b P = rationalSquareClass x := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    simp only [twoIsogenyClass]
    split_ifs with hx
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨x, y, hx, ?_, rfl⟩)
      have := (onCurve_iff_equation a b x y).mpr h.1
      unfold OnCurve at this
      linear_combination this

/-- The point `(X / Z², Y / Z³)` of `y² = x³ + a x² + b x`, with integer arithmetic. -/
def checkA (a b : ℤ) (cols : List ℤ) (g : Gen) : Bool :=
  g.Y * g.Y == g.X * g.X * g.X + a * g.X * g.X * (g.Z * g.Z) + b * g.X * (g.Z * g.Z * g.Z * g.Z) &&
    g.Z != 0 && g.S != 0 && (if g.X = 0 then b else g.X) == maskZ cols g.code * (g.S * g.S)

theorem checkA_mem_image {a b : ℚ} [(twoTorsionModel a b).IsElliptic] {aZ bZ : ℤ}
    (haZ : (aZ : ℚ) = a) (hbZ : (bZ : ℚ) = b) {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {g : Gen}
    (hg : checkA aZ bZ (columnsZ P) g = true) :
    rationalSquareClass (maskQ (columnsZ P) g.code) ∈ twoIsogenyImage a b := by
  simp only [checkA, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hg
  obtain ⟨⟨⟨hcurve, hZ⟩, hS⟩, hclass⟩ := hg
  have hZq : (g.Z : ℚ) ≠ 0 := by exact_mod_cast hZ
  have hSq : (g.S : ℚ) ≠ 0 := by exact_mod_cast hS
  have hcq : (g.Y : ℚ) * g.Y = g.X * g.X * g.X + a * g.X * g.X * (g.Z * g.Z) +
      b * g.X * (g.Z * g.Z * g.Z * g.Z) := by
    rw [← haZ, ← hbZ]
    exact_mod_cast hcurve
  have hΔ : (model a b).Δ ≠ 0 := (twoTorsionModel a b).isUnit_Δ.ne_zero
  have hon : OnCurve a b ((g.X : ℚ) / g.Z ^ 2) ((g.Y : ℚ) / g.Z ^ 3) := by
    unfold OnCurve
    have key : ((g.Y : ℚ) / g.Z ^ 3) ^ 2 - (((g.X : ℚ) / g.Z ^ 2) ^ 3 +
        a * ((g.X : ℚ) / g.Z ^ 2) ^ 2 + b * ((g.X : ℚ) / g.Z ^ 2)) =
        ((g.Y : ℚ) * g.Y - (g.X * g.X * g.X + a * g.X * g.X * (g.Z * g.Z) +
          b * g.X * (g.Z * g.Z * g.Z * g.Z))) / g.Z ^ 6 := by
      field_simp
    rw [hcq, sub_self, zero_div] at key
    exact sub_eq_zero.mp key
  have hmask0 := maskQ_ne_zero _ (columnsZ_ne_zero hP) g.code
  have hns : (twoTorsionModel a b).toAffine.Nonsingular ((g.X : ℚ) / g.Z ^ 2)
      ((g.Y : ℚ) / g.Z ^ 3) := by
    simpa only [twoTorsionModel, model] using onCurve_nonsingular hΔ hon
  refine ⟨.some _ _ hns, ?_⟩
  change (if (g.X : ℚ) / g.Z ^ 2 = 0 then rationalSquareClass b
    else rationalSquareClass ((g.X : ℚ) / g.Z ^ 2)) = _
  by_cases hx : g.X = 0
  · rw [ite_eq_left (by simp [hx]), ← hbZ]
    rw [ite_eq_left hx] at hclass
    have : (bZ : ℚ) = maskQ (columnsZ P) g.code * (g.S : ℚ) ^ 2 := by
      rw [← maskZ_cast, pow_two]
      exact_mod_cast hclass
    rw [this, rationalSquareClass_mul_square hmask0 hSq]
  · have hxq : (g.X : ℚ) ≠ 0 := by exact_mod_cast hx
    rw [ite_eq_right (div_ne_zero hxq (pow_ne_zero 2 hZq))]
    rw [ite_eq_right hx] at hclass
    have : (g.X : ℚ) / g.Z ^ 2 = maskQ (columnsZ P) g.code * ((g.S : ℚ) / g.Z) ^ 2 := by
      rw [← maskZ_cast, div_pow, mul_div_assoc', pow_two (g.S : ℚ)]
      congr 1
      exact_mod_cast hclass
    rw [this, rationalSquareClass_mul_square hmask0 (div_ne_zero hSq hZq)]

/-! ## Classes as masks -/

/-- Different bounded masks give different classes. -/
theorem mask_class_injOn {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) (hnd : P.Nodup) :
    Set.InjOn (fun code => rationalSquareClass (maskQ (columnsZ P) code))
      {c | c < 2 ^ (P.length + 1)} := by
  intro c1 h1 c2 h2 h
  have hv := congrArg Additive.ofMul h
  simp only at hv
  rw [← squareClassLinearMap_vector P hP, ← squareClassLinearMap_vector P hP] at hv
  exact Binary.vector_injective_bounded h1 h2
    (signedPrime_squareClassLinearMap_injective (primesOf P) (primesOf_prime hP)
      (primesOf_injective hnd) hv)

/-- The image lies in the classes of the masks when `b` divides the square of the product. -/
theorem image_mem_mask' {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) (hnd : P.Nodup) {aZ bZ : ℤ}
    (hbd : bZ ∣ ((P.prod : ℕ) : ℤ) ^ 2) {q : RationalSquareClasses}
    (hq : q ∈ twoIsogenyImage (aZ : ℚ) (bZ : ℚ)) :
    ∃ code < 2 ^ (P.length + 1), q = rationalSquareClass (maskQ (columnsZ P) code) := by
  have hsupp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ bZ → p ∈ Set.range (primesOf P) := by
    intro p hp hd
    have h1 : (p : ℤ) ∣ ((P.prod : ℕ) : ℤ) ^ 2 := hd.trans hbd
    have h2 : p ∣ P.prod ^ 2 := by exact_mod_cast h1
    exact mem_range_primesOf (mem_of_dvd_prod hP hp (hp.dvd_of_dvd_pow h2))
  obtain ⟨v, hv⟩ := integral_twoIsogenyImage_mem_signedPrime_range aZ bZ (primesOf P)
    (primesOf_prime hP) (primesOf_injective hnd) hsupp hq
  obtain ⟨⟨code, hc⟩, rfl⟩ := (Binary.codeVector_bijective (P.length + 1)).2 v
  refine ⟨code, hc, ?_⟩
  change squareClassLinearMap _ (Binary.vector _ code) = _ at hv
  rw [squareClassLinearMap_vector P hP code] at hv
  exact (Additive.ofMul.injective hv).symm

theorem maskQ_pos : ∀ (cs : List ℤ), (∀ c ∈ cs, 0 < c) → ∀ code, 0 < maskQ cs code
  | [], _, _ => by simp [maskQ]
  | c :: cs, h, code => by
    rw [maskQ]
    have hc : (0 : ℚ) < c := by exact_mod_cast h c (List.mem_cons_self ..)
    have := maskQ_pos cs (fun d hd => h d (List.mem_cons_of_mem _ hd)) (code / 2)
    split_ifs <;> positivity

/-- An odd mask (the sign column taken) is negative. -/
theorem maskQ_neg_of_odd (P : List ℕ) (hP : ∀ p ∈ P, p.Prime) {code : ℕ} (h : code % 2 = 1) :
    maskQ (columnsZ P) code < 0 := by
  rw [columnsZ, maskQ, ite_eq_left h]
  have := maskQ_pos (P.map (fun p : ℕ => (p : ℤ)))
    (fun c hc => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact_mod_cast (hP p hp).pos) (code / 2)
  push_cast
  linarith

/-! ## The quartics of the other side -/

/-- `c m⁴ + a m² e² + C e⁴`. -/
def quart (c a C m e : Int) : Int :=
  c * (m * m * (m * m)) + a * (m * m) * (e * e) + C * (e * e * (e * e))

/-- The set `S` contains every square modulo `P`. -/
def squaresIn (P S : Nat) : Bool := allBelow P (fun k => bit S (res P ((k : Int) * k)))

/-- No pair of residues, not both divisible by `p`, makes `quart` a square modulo `P`. -/
def quartCheck (P p : Nat) (c a C : Int) (S : Nat) : Bool :=
  allBelow P (fun i => allBelow P (fun j =>
    (i % p == 0 && j % p == 0) || !(bit S (res P (quart c a C i j)))))

theorem no_quartic {P p : Nat} {c a C : Int} {S : Nat} (hP : 0 < P) (hp : 1 < p) (hpP : p ∣ P)
    (hS : squaresIn P S = true) (hq : quartCheck P p c a C S = true) {M e N : Int}
    (hMe : IsCoprime M e) (h : N * N = quart c a C M e) : False := by
  have hi := res_modEq hP M
  have hj := res_modEq hP e
  have hk := res_modEq hP N
  have e1 : res P ((res P N : Int) * (res P N : Int)) =
      res P (quart c a C (res P M) (res P e)) := by
    apply res_eq_of_modEq
    calc ((res P N : Nat) : Int) * (res P N : Nat) ≡ N * N [ZMOD P] := hk.mul hk
      _ = quart c a C M e := h
      _ ≡ quart c a C (res P M) (res P e) [ZMOD P] := by
        unfold quart
        gcongr
  have hbit : bit S (res P (quart c a C (res P M) (res P e))) = true := by
    have h1 : bit S (res P ((res P N : Int) * (res P N : Int))) = true :=
      allBelow_spec hS (res P N) (res_lt hP N)
    rwa [e1] at h1
  have h2 : ((res P M % p == 0 && res P e % p == 0) ||
      !(bit S (res P (quart c a C (res P M) (res P e))))) = true :=
    allBelow_spec (allBelow_spec hq (res P M) (res_lt hP M)) (res P e) (res_lt hP e)
  rw [hbit] at h2
  simp only [Bool.not_true, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h2
  have hpM := (res_dvd hP hpP M).mp h2.1
  have hpe := (res_dvd hP hpP e).mp h2.2
  have hu := hMe.isUnit_of_dvd' hpM hpe
  rw [Int.isUnit_iff] at hu
  omega

/-- A point of `y² = x³ + a x² + b x` with `x = c s²` and `c C = b` gives a coprime solution
of `N² = c M⁴ + a M² e² + C e⁴`. -/
theorem quartic_of_point' {a b c C : ℤ} (hc : c ≠ 0) (hcC : c * C = b) {x y s : ℚ}
    (hs : s ≠ 0) (hx : x = c * s ^ 2) (hcur : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    ∃ M e N : ℤ, IsCoprime M e ∧ N * N = quart c a C M e := by
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hbq : (c : ℚ) * C = b := by exact_mod_cast hcC
  have hM : (s.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr hs
  have hsM : s * ((s.den : ℤ) : ℚ) = s.num := by
    push_cast
    exact Rat.mul_den_eq_num s
  have hcop : IsCoprime s.num (s.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using s.reduced
  set M : ℤ := s.num
  set e : ℤ := (s.den : ℤ)
  have hX : x * (e : ℚ) ^ 2 = c * (M : ℚ) ^ 2 := by
    rw [hx, ← hsM]
    ring
  set Nq : ℚ := y * (e : ℚ) ^ 3 / (c * M) with hNq
  have hNq' : Nq * (c * M) = y * (e : ℚ) ^ 3 := by
    rw [hNq, div_mul_cancel₀ _ (mul_ne_zero hcq hM)]
  have key : Nq ^ 2 * (c * M) ^ 2 = ((quart c a C M e : ℤ) : ℚ) * (c * M) ^ 2 := by
    have h1 : Nq ^ 2 * (c * M) ^ 2 = (y * (e : ℚ) ^ 3) ^ 2 := by
      rw [← hNq']
      ring
    have h2 : (y * (e : ℚ) ^ 3) ^ 2 = (x * (e : ℚ) ^ 2) ^ 3 +
        a * (x * (e : ℚ) ^ 2) ^ 2 * (e : ℚ) ^ 2 + b * (x * (e : ℚ) ^ 2) * (e : ℚ) ^ 4 := by
      rw [mul_pow, hcur]
      ring
    rw [h1, h2, hX]
    simp only [quart]
    push_cast
    linear_combination (-(c : ℚ) * (M : ℚ) ^ 2 * (e : ℚ) ^ 4) * hbq
  have hK : Nq ^ 2 = ((quart c a C M e : ℤ) : ℚ) :=
    mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hcq hM)) key
  refine ⟨M, e, Nq.num, hcop, ?_⟩
  have h3 := eq_num_of_sq_eq_int hK
  have h4 : ((Nq.num * Nq.num : ℤ) : ℚ) = ((quart c a C M e : ℤ) : ℚ) := by
    rw [Int.cast_mul, h3, ← hK]
    ring
  exact_mod_cast h4

/-- A class `[c] ≠ 1` whose quartic has no coprime solution is not in the image, when `[b] = 1`. -/
theorem not_mem_of_quart {a b c C : ℤ} (hc : c ≠ 0) (hcC : c * C = b)
    (hns : rationalSquareClass (c : ℚ) ≠ 1) (hb : rationalSquareClass (b : ℚ) = 1)
    (hq : ∀ M e N : ℤ, IsCoprime M e → N * N = quart c a C M e → False) :
    rationalSquareClass (c : ℚ) ∉ twoIsogenyImage (a : ℚ) (b : ℚ) := by
  rintro ⟨P, hP⟩
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  rcases class_cases P with h | h | ⟨x, y, hx, hcur, h⟩ <;> rw [h] at hP
  · exact hns hP.symm
  · exact hns (hP ▸ hb)
  · have h1 : rationalSquareClass (x * c) = 1 := by
      rw [rationalSquareClass_mul hx hc0, hP, rationalSquareClass_mul_self]
    obtain ⟨r, hr0, hr⟩ := (rationalSquareClass_eq_one_iff (mul_ne_zero hx hc0)).mp h1
    have hxs : x = c * (r / c) ^ 2 := by
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hc0)]
      linear_combination (c : ℚ) * hr
    obtain ⟨M, e, N, hMe, hN⟩ := quartic_of_point' hc hcC (div_ne_zero hr0 hc0) hxs hcur
    exact hq M e N hMe hN

/-- A negative number is not a square. -/
theorem class_ne_one_of_neg {c : ℚ} (hc : c < 0) : rationalSquareClass c ≠ 1 := by
  intro h
  obtain ⟨r, -, hr⟩ := (rationalSquareClass_eq_one_iff hc.ne).mp h
  nlinarith [sq_nonneg r]

/-! ## `n = 2379` -/

theorem primes_A : ∀ p ∈ [2, 3, 13, 61], p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

theorem primes_B : ∀ p ∈ [3, 13, 61], p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- Points of `y² = x³ − 7137 x² + 11319282 x` in the 15 nontrivial positive classes. -/
def gensA : List Gen :=
  [⟨0, 0, 1, 2379, 2⟩, ⟨1083, 71820, 1, 19, 4⟩, ⟨3773094, -4754098440, 19, 793, 6⟩,
    ⟨10725139477, 183258641283965, 1462, 28723, 8⟩,
    ⟨1861102415016, -624761432210815380, 28723, 267546, 10⟩, ⟨53391, 4614714, 5, 37, 12⟩,
    ⟨7255950, -4640905620, 37, 305, 14⟩, ⟨102541, 28223785, 2, 41, 16⟩,
    ⟨742248, -4188134340, 41, 78, 18⟩, ⟨7815239175, 9190199565810990, 5777, 6535, 20⟩,
    ⟨2064298633566, -2745986628521996964, 6535, 75101, 22⟩, ⟨971425, 418184585, 12, 35, 24⟩,
    ⟨2055456, -2580796296, 35, 36, 26⟩, ⟨2379, 0, 1, 1, 28⟩, ⟨4758, 0, 1, 1, 30⟩]

/-- The 16 positive classes: the even masks. -/
def evenCodes : Finset ℕ := (Finset.range 32).filter (fun c => c % 2 = 0)

theorem mem_evenCodes {c : ℕ} : c ∈ evenCodes ↔ c < 32 ∧ c % 2 = 0 := by
  simp [evenCodes]

theorem image_A :
    twoIsogenyImage (-7137 : ℚ) 11319282 =
      (fun code => rationalSquareClass (maskQ (columnsZ [2, 3, 13, 61]) code)) '' evenCodes := by
  have : (twoTorsionModel (-7137 : ℚ) 11319282).IsElliptic :=
    model_isElliptic (by norm_num) (by norm_num)
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨code, hc, rfl⟩ := image_mem_mask' primes_A (by decide) (aZ := -7137)
      (bZ := 11319282) (by norm_num) (by exact_mod_cast hq)
    norm_num at hc
    refine ⟨code, Finset.mem_coe.mpr (mem_evenCodes.mpr ⟨hc, ?_⟩), rfl⟩
    by_contra hodd
    have hneg := maskQ_neg_of_odd [2, 3, 13, 61] primes_A (by omega : code % 2 = 1)
    have := LocalValuations.twoIsogenyImage_positive (by norm_num) (by norm_num) hq
      hneg.ne rfl
    linarith
  · rintro q ⟨code, hcode, rfl⟩
    replace hcode := mem_evenCodes.mp (Finset.mem_coe.mp hcode)
    have hall : ∀ g ∈ gensA, checkA (-7137) 11319282 (columnsZ [2, 3, 13, 61]) g = true := by
      rw [← List.all_eq_true]
      decide +kernel
    have hcov : ∀ c < 32, c % 2 = 0 → c = 0 ∨ ∃ g ∈ gensA, g.code = c := by decide +kernel
    rcases hcov code hcode.1 hcode.2 with rfl | ⟨g, hg, rfl⟩
    · show rationalSquareClass (maskQ (columnsZ [2, 3, 13, 61]) 0) ∈ _
      rw [show maskQ (columnsZ [2, 3, 13, 61]) 0 = 1 by norm_num [maskQ, columnsZ],
        rationalSquareClass_one]
      exact ⟨0, rfl⟩
    · exact checkA_mem_image (by norm_num) (by norm_num) primes_A (hall g hg)

theorem image_card_A : Nat.card (twoIsogenyImage (-7137 : ℚ) 11319282) = 2 ^ 4 := by
  have hinj : Set.InjOn (fun code => rationalSquareClass (maskQ (columnsZ [2, 3, 13, 61]) code))
      (evenCodes : Set ℕ) :=
    (mask_class_injOn primes_A (by decide)).mono (fun c hc => by
      have := (mem_evenCodes.mp (Finset.mem_coe.mp hc)).1
      show c < 32
      omega)
  rw [image_A, Nat.card_coe_set_eq, hinj.ncard_image, Set.ncard_coe_finset]
  decide

/-- The masks of the other side, with their modulus: `(code, c, C, P, p, S)`. -/
theorem not_mem_B {c C : ℤ} {P p S : ℕ} (hc : c ≠ 0) (hcC : c * C = 5659641)
    (hns : rationalSquareClass (c : ℚ) ≠ 1) (hP : 0 < P) (hp : 1 < p) (hpP : p ∣ P)
    (hS : squaresIn P S = true) (hq : quartCheck P p c 14274 C S = true) :
    rationalSquareClass (c : ℚ) ∉ twoIsogenyImage (14274 : ℚ) 5659641 := by
  have := not_mem_of_quart (a := 14274) hc hcC hns
    (by rw [show ((5659641 : ℤ) : ℚ) = 2379 ^ 2 by norm_num, rationalSquareClass_square])
    (fun M e N hMe h => no_quartic hP hp hpP hS hq hMe h)
  exact_mod_cast this

theorem image_B : twoIsogenyImage (14274 : ℚ) 5659641 = {1} := by
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨code, hc, rfl⟩ := image_mem_mask' primes_B (by decide) (aZ := 14274)
      (bZ := 5659641) (by norm_num) (by exact_mod_cast hq)
    norm_num at hc
    have s9 : squaresIn 9 147 = true := by decide +kernel
    have s16 : squaresIn 16 531 = true := by decide +kernel
    have s169 : squaresIn 169 516886613011517927009227417550539545172651979003419 = true := by
      decide +kernel
    interval_cases code
    · simp [maskQ, columnsZ]
    · have h := not_mem_B (c := -1) (C := -5659641)
        (by norm_num) (by norm_num) (class_ne_one_of_neg (by norm_num)) (by norm_num) (by norm_num)
        (by norm_num : 2 ∣ 16) s16 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := 3) (C := 1886547)
        (by norm_num) (by norm_num)
        (by exact_mod_cast class_ne_one (m := 3) (p := 3) (by norm_num) (by decide) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num : 3 ∣ 9) s9 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := -3) (C := -1886547)
        (by norm_num) (by norm_num) (class_ne_one_of_neg (by norm_num)) (by norm_num) (by norm_num)
        (by norm_num : 3 ∣ 9) s9 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := 13) (C := 435357)
        (by norm_num) (by norm_num)
        (by exact_mod_cast class_ne_one (m := 13) (p := 13) (by norm_num) (by decide) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num : 2 ∣ 16) s16 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := -13) (C := -435357)
        (by norm_num) (by norm_num) (class_ne_one_of_neg (by norm_num)) (by norm_num) (by norm_num)
        (by norm_num : 2 ∣ 16) s16 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := 39) (C := 145119)
        (by norm_num) (by norm_num)
        (by exact_mod_cast class_ne_one (m := 39) (p := 3) (by norm_num) (by decide) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num : 3 ∣ 9) s9 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := -39) (C := -145119)
        (by norm_num) (by norm_num) (class_ne_one_of_neg (by norm_num)) (by norm_num) (by norm_num)
        (by norm_num : 3 ∣ 9) s9 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := 61) (C := 92781)
        (by norm_num) (by norm_num)
        (by exact_mod_cast class_ne_one (m := 61) (p := 61) (by norm_num) (by decide) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num : 2 ∣ 16) s16 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := -61) (C := -92781)
        (by norm_num) (by norm_num) (class_ne_one_of_neg (by norm_num)) (by norm_num) (by norm_num)
        (by norm_num : 2 ∣ 16) s16 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := 183) (C := 30927)
        (by norm_num) (by norm_num)
        (by exact_mod_cast class_ne_one (m := 183) (p := 3) (by norm_num) (by decide) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num : 3 ∣ 9) s9 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := -183) (C := -30927)
        (by norm_num) (by norm_num) (class_ne_one_of_neg (by norm_num)) (by norm_num) (by norm_num)
        (by norm_num : 3 ∣ 9) s9 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := 793) (C := 7137)
        (by norm_num) (by norm_num)
        (by exact_mod_cast class_ne_one (m := 793) (p := 13) (by norm_num) (by decide) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num : 13 ∣ 169) s169 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := -793) (C := -7137)
        (by norm_num) (by norm_num) (class_ne_one_of_neg (by norm_num)) (by norm_num) (by norm_num)
        (by norm_num : 2 ∣ 16) s16 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := 2379) (C := 2379)
        (by norm_num) (by norm_num)
        (by exact_mod_cast class_ne_one (m := 2379) (p := 3) (by norm_num) (by decide) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num : 3 ∣ 9) s9 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
    · have h := not_mem_B (c := -2379) (C := -2379)
        (by norm_num) (by norm_num) (class_ne_one_of_neg (by norm_num)) (by norm_num) (by norm_num)
        (by norm_num : 3 ∣ 9) s9 (by decide +kernel)
      norm_num [maskQ, columnsZ] at hq h
      exact (h hq).elim
  · rintro q rfl
    exact ⟨0, rfl⟩

theorem image_card_B : Nat.card (twoIsogenyImage (14274 : ℚ) 5659641) = 2 ^ 0 := by
  rw [image_B]
  simp

/-- The model `y² = x³ − 7137 x² + 11319282 x` has rank exactly 2. -/
theorem hasExactRank_A : HasExactRank (twoTorsionModel (-7137 : ℚ) 11319282) 2 := by
  have : (twoTorsionModel (-7137 : ℚ) 11319282).IsElliptic :=
    model_isElliptic (by norm_num) (by norm_num)
  refine hasExactRank_of_twoIsogeny_image_cardinalities (-7137) 11319282 2 4 0
    ⟨image_card_A, ?_⟩ rfl
  rw [show (-2 * (-7137 : ℚ)) = 14274 by norm_num,
    show ((-7137 : ℚ) ^ 2 - 4 * 11319282) = 5659641 by norm_num]
  exact image_card_B

/-- `x ↦ x − 2379` takes `E_2379` to the model above. -/
def shift : VariableChange ℚ := ⟨1, -2379, 0, 0⟩

theorem shift_E : shift • ((CongruentNumberCurves.E (2379 : ℚ)) : WeierstrassCurve ℚ) =
    twoTorsionModel (-7137 : ℚ) 11319282 := by
  ext <;> simp [shift, twoTorsionModel, variableChange_def] <;> norm_num

end CongruentNumberCurves.RankV2.ExactRank2379

namespace CongruentNumberCurves

open RankCertificates RankCertificates.Normalization CongruentNumberCurves.RankV2.ExactRank2379

theorem rank_E2379 : Module.rank ℤ (E (2379 : ℚ)).Point = 2 := by
  have : ((E (2379 : ℚ)) : WeierstrassCurve ℚ).IsElliptic :=
    (model_isElliptic (by norm_num) (by norm_num) : (model 0 (-(2379 : ℚ) ^ 2)).IsElliptic)
  have e := (WeierstrassCurve.Affine.Point.equivOfEq shift_E).symm.trans
    (WeierstrassCurve.Affine.Point.equivVariableChange _ _)
  have h := (hasExactRank_iff_of_addEquiv e 2).mp hasExactRank_A
  unfold HasExactRank rationalRank at h
  exact h

end CongruentNumberCurves
