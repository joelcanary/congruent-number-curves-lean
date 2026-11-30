/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
The points used come from the LMFDB congruent-number data of Randall L. Rathbun (CC BY-SA 4.0); the definition
`congruentNumber` is from google-deepmind/formal-conjectures (Apache License 2.0, see LICENSES/Apache-2.0.txt).
-/

module

public import CongruentNumberCurves.Basic

/-!
# Rank at least two and three: halving criteria and 2-descent certificates
-/

@[expose] public section

open WeierstrassCurve

namespace CongruentNumberCurves

local notation "v" => padicValRat 2

variable {n : ℚ}

/-! ### Rank at least two: a halving criterion and a 2-descent certificate

If `R = 2 S` is an affine point of `E_n`, then `x(R)`, `x(R) - n` and `x(R) + n` are rational squares (the classical
identity `x(2S) - e = ((x_S - e)² - (e - e')(e - e''))² / (4 y_S²)` for each root `e`). Since the torsion of `E_n(ℚ)`
is `{O, (0,0), (n,0), (-n,0)}` (above), two points `P₁, P₂` are independent as soon as none of the twelve points
`ε P₁ + η P₂ + t` (`(ε, η) ≠ (0, 0)`, `t` torsion) passes that test: the rank is then at least 2. -/

/-- **Halving criterion.** -/
lemma isSquare_of_two_nsmul {x y : ℚ} {hR : (E n).Nonsingular x y} {S : (E n).Point}
    (hS : 2 • S = Affine.Point.some x y hR) :
    IsSquare x ∧ IsSquare (x - n) ∧ IsSquare (x + n) := by
  match S, hS with
  | .zero, hS =>
    have h0 : (Affine.Point.some x y hR : (E n).Point) = 0 := by rw [← hS, two_nsmul]; rfl
    cases h0
  | .some xs ys hs, hS =>
    have heq := equation_iff.mp hs.1
    by_cases hy : ys = 0
    · subst hy
      rw [two_nsmul_of_y_eq hs] at hS
      cases hS
    · have hneg : ys ≠ (E n).negY xs ys := by
        simp only [Affine.negY]
        intro h
        exact hy (by linear_combination h / 2)
      rw [two_nsmul, Affine.Point.add_self_of_Y_ne hneg] at hS
      injection hS with hx
      have hslope : (E n).slope xs xs ys ys = (3 * xs ^ 2 - n ^ 2) / (2 * ys) := by
        rw [Affine.slope_of_Y_ne rfl hneg]
        simp only [Affine.negY]
        congr 1 <;> ring
      rw [hslope] at hx
      simp only [Affine.addX, zero_mul, add_zero, sub_zero] at hx
      have hD : xs ^ 3 - n ^ 2 * xs ≠ 0 := by rw [← heq]; exact pow_ne_zero 2 hy
      have hl : ((3 * xs ^ 2 - n ^ 2) / (2 * ys)) ^ 2 = (3 * xs ^ 2 - n ^ 2) ^ 2 / (4 * (xs ^ 3 - n ^ 2 * xs)) := by
        rw [div_pow, mul_pow, heq]; norm_num
      have hsq : ∀ a : ℚ, a / (2 * ys) * (a / (2 * ys)) = a ^ 2 / (4 * (xs ^ 3 - n ^ 2 * xs)) := by
        intro a; rw [← heq]; field_simp; ring
      refine ⟨⟨(xs ^ 2 + n ^ 2) / (2 * ys), ?_⟩, ⟨((xs - n) ^ 2 - 2 * n ^ 2) / (2 * ys), ?_⟩,
        ⟨((xs + n) ^ 2 - 2 * n ^ 2) / (2 * ys), ?_⟩⟩ <;> rw [← hx, hsq] <;> simp only [hl] <;>
        generalize hDd : xs ^ 3 - n ^ 2 * xs = D at hD ⊢ <;> field_simp <;> subst hDd <;> ring

/-- An `x`-coordinate that fails the halving test. -/
def NotHalf (n X : ℚ) : Prop := ¬ IsSquare X ∨ ¬ IsSquare (X - n) ∨ ¬ IsSquare (X + n)

lemma not_two_nsmul {X Y : ℚ} {h : (E n).Nonsingular X Y} (hX : NotHalf n X) (S : (E n).Point) :
    2 • S ≠ Affine.Point.some X Y h := fun hS => by
  obtain ⟨a, b, c⟩ := isSquare_of_two_nsmul hS
  rcases hX with hX | hX | hX <;> contradiction

/-- **Two points are independent if no combination `ε P₁ + η P₂ + t` is a double** (any abelian group). -/
theorem eq_zero_of_isOfFinAddOrder {G : Type*} [AddCommGroup G] {P₁ P₂ : G}
    (H : ∀ ε η : ℕ, ε < 2 → η < 2 → ε + η ≠ 0 → ∀ t S : G, IsOfFinAddOrder t →
      2 • S ≠ ε • P₁ + η • P₂ + t) :
    ∀ a b : ℤ, IsOfFinAddOrder (a • P₁ + b • P₂) → a = 0 ∧ b = 0 := by
  intro a b
  induction hN : a.natAbs + b.natAbs using Nat.strong_induction_on generalizing a b with
  | _ N ih =>
    intro hfin
    obtain ⟨ε, a', hε, rfl⟩ : ∃ ε a' : _, ε < 2 ∧ a = 2 * a' + ((ε : ℕ) : ℤ) :=
      ⟨(a % 2).toNat, a / 2, by omega, by
        have := Int.emod_nonneg a (by norm_num : (2 : ℤ) ≠ 0); rw [Int.toNat_of_nonneg this]; omega⟩
    obtain ⟨η, b', hη, rfl⟩ : ∃ η b' : _, η < 2 ∧ b = 2 * b' + ((η : ℕ) : ℤ) :=
      ⟨(b % 2).toNat, b / 2, by omega, by
        have := Int.emod_nonneg b (by norm_num : (2 : ℤ) ≠ 0); rw [Int.toNat_of_nonneg this]; omega⟩
    by_cases hev : ε + η = 0
    · -- both even: halve and use the induction hypothesis
      obtain ⟨rfl, rfl⟩ : ε = 0 ∧ η = 0 := by omega
      have e : (2 * a' + ((0 : ℕ) : ℤ)) • P₁ + (2 * b' + ((0 : ℕ) : ℤ)) • P₂ = 2 • (a' • P₁ + b' • P₂) := by
        simp only [← natCast_zsmul]
        module
      rw [e] at hfin
      have hfin' : IsOfFinAddOrder (a' • P₁ + b' • P₂) := by
        obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * 2, by omega, by rw [← smul_smul]; exact hmx⟩
      have h2a : (2 * a' + ((0 : ℕ) : ℤ)).natAbs = 2 * a'.natAbs := by
        rw [Nat.cast_zero, add_zero, Int.natAbs_mul]; rfl
      have h2b : (2 * b' + ((0 : ℕ) : ℤ)).natAbs = 2 * b'.natAbs := by
        rw [Nat.cast_zero, add_zero, Int.natAbs_mul]; rfl
      by_cases h0 : a' = 0 ∧ b' = 0
      · obtain ⟨rfl, rfl⟩ := h0; simp
      · exfalso
        have hpos : 0 < a'.natAbs + b'.natAbs := by
          rcases Nat.eq_zero_or_pos (a'.natAbs + b'.natAbs) with h | h
          · exact absurd ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩ h0
          · exact h
        exact h0 (ih _ (by omega) a' b' rfl hfin')
    · -- one of them odd: reduce modulo 2E
      exfalso
      refine H ε η hε hη hev _ (-(a' • P₁ + b' • P₂)) hfin.neg ?_
      simp only [← natCast_zsmul]
      module

/-- **Rank at least two** from the halving test. -/
theorem two_le_rank_of_halving {G : Type} [AddCommGroup G] {P₁ P₂ : G}
    (H : ∀ ε η : ℕ, ε < 2 → η < 2 → ε + η ≠ 0 → ∀ t S : G, IsOfFinAddOrder t →
      2 • S ≠ ε • P₁ + η • P₂ + t) :
    2 ≤ Module.rank ℤ G := by
  have hli : LinearIndependent ℤ ![P₁, P₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    exact eq_zero_of_isOfFinAddOrder H s t (by rw [hst]; exact IsOfFinAddOrder.zero)
  simpa using hli.cardinal_le_rank

/-! ### The certificate: explicit sums and non-squares -/

lemma some_congr_X {X X' Y : ℚ} (hX : X = X') (h : (E n).Nonsingular X Y) :
    ∃ h' : (E n).Nonsingular X' Y, (Affine.Point.some X Y h : (E n).Point) = Affine.Point.some X' Y h' := by
  subst hX; exact ⟨h, rfl⟩

/-- The `x`-coordinate of a sum of two affine points with different `x`. -/
lemma add_some_X {x₁ x₂ y₁ y₂ : ℚ} {h₁ : (E n).Nonsingular x₁ y₁} {h₂ : (E n).Nonsingular x₂ y₂}
    (hx : x₁ ≠ x₂) :
    ∃ Y, ∃ h : (E n).Nonsingular (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) Y,
      Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ = Affine.Point.some _ Y h := by
  rw [Affine.Point.add_of_X_ne hx]
  obtain ⟨h', e⟩ := some_congr_X (n := n)
    (show (E n).addX x₁ x₂ ((E n).slope x₁ x₂ y₁ y₂) = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ by
      rw [Affine.slope_of_X_ne hx]; simp only [Affine.addX]; ring)
    (Affine.nonsingular_add h₁ h₂ fun hxy => hx hxy.left)
  exact ⟨_, h', e⟩

/-- `x(P + (e, 0))` depends only on `x(P)`. -/
def Tr (n x e : ℚ) : ℚ := (x ^ 3 - n ^ 2 * x) / (x - e) ^ 2 - x - e

lemma add_torsion_X {x y e : ℚ} {h : (E n).Nonsingular x y} {he : (E n).Nonsingular e 0} (hx : x ≠ e) :
    ∃ Y, ∃ h' : (E n).Nonsingular (Tr n x e) Y,
      Affine.Point.some x y h + Affine.Point.some e 0 he = Affine.Point.some _ Y h' := by
  obtain ⟨Y, h1, e1⟩ := add_some_X (h₁ := h) (h₂ := he) hx
  have heq := equation_iff.mp h.1
  obtain ⟨h2, e2⟩ := some_congr_X (n := n) (X' := Tr n x e) (by rw [Tr, sub_zero, div_pow, heq]) h1
  exact ⟨Y, h2, e1.trans e2⟩

/-- What the certificate checks for each of `x(P₁)`, `x(P₂)`, `x(P₁ + P₂)`. -/
def Cert (n x : ℚ) : Prop :=
  x ≠ 0 ∧ x ≠ n ∧ x ≠ -n ∧ NotHalf n x ∧ NotHalf n (Tr n x 0) ∧ NotHalf n (Tr n x n) ∧
    NotHalf n (Tr n x (-n))

lemma not_two_nsmul_add_torsion (hn : n ≠ 0) {x y : ℚ} {h : (E n).Nonsingular x y} (hc : Cert n x)
    (t S : (E n).Point) (ht : IsOfFinAddOrder t) : 2 • S ≠ Affine.Point.some x y h + t := by
  obtain ⟨h0, h1, h2, c, c0, c1, c2⟩ := hc
  match t, ht with
  | .zero, _ =>
    show 2 • S ≠ Affine.Point.some x y h + 0
    rw [add_zero]; exact not_two_nsmul c S
  | .some e y' he, ht =>
    obtain ⟨rfl, he'⟩ := (isOfFinAddOrder_some_iff hn he).mp ht
    rcases he' with rfl | rfl | rfl
    · obtain ⟨Y, h', eq⟩ := add_torsion_X (h := h) (he := he) h0
      rw [eq]; exact not_two_nsmul c0 S
    · obtain ⟨Y, h', eq⟩ := add_torsion_X (h := h) (he := he) h1
      rw [eq]; exact not_two_nsmul c1 S
    · obtain ⟨Y, h', eq⟩ := add_torsion_X (h := h) (he := he) h2
      rw [eq]; exact not_two_nsmul c2 S

/-- **The rank-two certificate.** Two points, and the twelve halving tests. -/
theorem two_le_rank_of_certificate (hn : n ≠ 0) {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hx : x₁ ≠ x₂)
    (c₁ : Cert n x₁) (c₂ : Cert n x₂) (c₃ : Cert n (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)) :
    2 ≤ Module.rank ℤ (E n).Point := by
  obtain ⟨Y₃, h₃, e₃⟩ := add_some_X (n := n) (h₁ := nonsingular_of_y_ne h₁ hy₁)
    (h₂ := nonsingular_of_y_ne h₂ hy₂) hx
  refine two_le_rank_of_halving (P₁ := Affine.Point.some x₁ y₁ (nonsingular_of_y_ne h₁ hy₁))
    (P₂ := Affine.Point.some x₂ y₂ (nonsingular_of_y_ne h₂ hy₂)) ?_
  intro ε η hε hη hne t S ht
  interval_cases ε <;> interval_cases η
  · omega
  · rw [zero_nsmul, zero_add, one_nsmul]; exact not_two_nsmul_add_torsion hn c₂ t S ht
  · rw [zero_nsmul, add_zero, one_nsmul]; exact not_two_nsmul_add_torsion hn c₁ t S ht
  · rw [one_nsmul, one_nsmul, e₃]; exact not_two_nsmul_add_torsion hn c₃ t S ht

/-- A negative rational is not a square. -/
lemma not_isSquare_of_neg {q : ℚ} (h : q < 0) : ¬ IsSquare q := fun ⟨r, hr⟩ => by
  nlinarith [mul_self_nonneg r]

/-- `a / b` is not a square if `a b` is not a square modulo some `p` (the cheap witness). -/
lemma not_isSquare_of_zmod {q : ℚ} (a : ℤ) (b : ℕ) (hq : q = a / b) (hb : b ≠ 0) (p : ℕ)
    (h : ¬ IsSquare (((a * b : ℤ)) : ZMod p)) : ¬ IsSquare q := by
  rintro ⟨r, hr⟩
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hsq : IsSquare (((a * b : ℤ)) : ℚ) := ⟨r * b, by
    push_cast
    have : (a : ℚ) = q * b := by rw [hq]; field_simp
    rw [this, hr]; ring⟩
  rw [Rat.isSquare_intCast_iff] at hsq
  exact h (hsq.map (Int.castRingHom (ZMod p)))

/-! ### Rank at least three -/

/-- Three points: no combination `ε₁ P₁ + ε₂ P₂ + ε₃ P₃ + t` is a double ⇒ independence. -/
theorem eq_zero_of_isOfFinAddOrder₃ {G : Type*} [AddCommGroup G] {P₁ P₂ P₃ : G}
    (H : ∀ ε₁ ε₂ ε₃ : ℕ, ε₁ < 2 → ε₂ < 2 → ε₃ < 2 → ε₁ + ε₂ + ε₃ ≠ 0 → ∀ t S : G, IsOfFinAddOrder t →
      2 • S ≠ ε₁ • P₁ + ε₂ • P₂ + ε₃ • P₃ + t) :
    ∀ a b c : ℤ, IsOfFinAddOrder (a • P₁ + b • P₂ + c • P₃) → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c
  induction hN : a.natAbs + b.natAbs + c.natAbs using Nat.strong_induction_on generalizing a b c with
  | _ N ih =>
    intro hfin
    have split : ∀ z : ℤ, ∃ ε z' : _, ε < 2 ∧ z = 2 * z' + ((ε : ℕ) : ℤ) := fun z =>
      ⟨(z % 2).toNat, z / 2, by omega, by
        have := Int.emod_nonneg z (by norm_num : (2 : ℤ) ≠ 0); rw [Int.toNat_of_nonneg this]; omega⟩
    obtain ⟨ε₁, a', h₁, rfl⟩ := split a
    obtain ⟨ε₂, b', h₂, rfl⟩ := split b
    obtain ⟨ε₃, c', h₃, rfl⟩ := split c
    by_cases hev : ε₁ + ε₂ + ε₃ = 0
    · obtain ⟨rfl, rfl, rfl⟩ : ε₁ = 0 ∧ ε₂ = 0 ∧ ε₃ = 0 := by omega
      have e : (2 * a' + ((0 : ℕ) : ℤ)) • P₁ + (2 * b' + ((0 : ℕ) : ℤ)) • P₂ + (2 * c' + ((0 : ℕ) : ℤ)) • P₃
          = 2 • (a' • P₁ + b' • P₂ + c' • P₃) := by
        simp only [← natCast_zsmul]
        module
      rw [e] at hfin
      have hfin' : IsOfFinAddOrder (a' • P₁ + b' • P₂ + c' • P₃) := by
        obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * 2, by omega, by rw [← smul_smul]; exact hmx⟩
      have k : ∀ z : ℤ, (2 * z + ((0 : ℕ) : ℤ)).natAbs = 2 * z.natAbs := fun z => by
        rw [Nat.cast_zero, add_zero, Int.natAbs_mul]; rfl
      rw [k, k, k] at hN
      by_cases h0 : a' = 0 ∧ b' = 0 ∧ c' = 0
      · obtain ⟨rfl, rfl, rfl⟩ := h0; simp
      · exfalso
        have hpos : 0 < a'.natAbs + b'.natAbs + c'.natAbs := by
          rcases Nat.eq_zero_or_pos (a'.natAbs + b'.natAbs + c'.natAbs) with h | h
          · exact absurd ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega),
              Int.natAbs_eq_zero.mp (by omega)⟩ h0
          · exact h
        exact h0 (ih _ (by omega) a' b' c' rfl hfin')
    · exfalso
      refine H ε₁ ε₂ ε₃ h₁ h₂ h₃ hev _ (-(a' • P₁ + b' • P₂ + c' • P₃)) hfin.neg ?_
      simp only [← natCast_zsmul]
      module

theorem three_le_rank_of_halving {G : Type} [AddCommGroup G] {P₁ P₂ P₃ : G}
    (H : ∀ ε₁ ε₂ ε₃ : ℕ, ε₁ < 2 → ε₂ < 2 → ε₃ < 2 → ε₁ + ε₂ + ε₃ ≠ 0 → ∀ t S : G, IsOfFinAddOrder t →
      2 • S ≠ ε₁ • P₁ + ε₂ • P₂ + ε₃ • P₃ + t) :
    3 ≤ Module.rank ℤ G := by
  have hli : LinearIndependent ℤ ![P₁, P₂, P₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := eq_zero_of_isOfFinAddOrder₃ H (g 0) (g 1) (g 2) (by
      rw [Fin.sum_univ_three] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hg
      rw [hg]; exact IsOfFinAddOrder.zero)
    intro i; fin_cases i <;> simp [this.1, this.2.1, this.2.2]
  simpa using hli.cardinal_le_rank

lemma some_congr_XY {X X' Y Y' : ℚ} (hX : X = X') (hY : Y = Y') (h : (E n).Nonsingular X Y) :
    ∃ h' : (E n).Nonsingular X' Y', (Affine.Point.some X Y h : (E n).Point) = Affine.Point.some X' Y' h' := by
  subst hX hY; exact ⟨h, rfl⟩

/-- A sum with both coordinates explicit (needed to keep adding). -/
lemma add_some_XY {x₁ x₂ y₁ y₂ X Y : ℚ} {h₁ : (E n).Nonsingular x₁ y₁} {h₂ : (E n).Nonsingular x₂ y₂}
    (hx : x₁ ≠ x₂) (hX : X = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)
    (hY : Y = (y₁ - y₂) / (x₁ - x₂) * (x₁ - X) - y₁) :
    ∃ h : (E n).Nonsingular X Y, Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ = Affine.Point.some X Y h := by
  rw [Affine.Point.add_of_X_ne hx]
  have eX : (E n).addX x₁ x₂ ((E n).slope x₁ x₂ y₁ y₂) = X := by
    rw [Affine.slope_of_X_ne hx, hX]; simp only [Affine.addX]; ring
  obtain ⟨h', e⟩ := some_congr_XY (n := n) eX
    (show (E n).addY x₁ x₂ y₁ ((E n).slope x₁ x₂ y₁ y₂) = Y by
      rw [Affine.slope_of_X_ne hx, hY, ← eX, Affine.slope_of_X_ne hx]
      simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]; ring)
    (Affine.nonsingular_add h₁ h₂ fun hxy => hx hxy.left)
  exact ⟨h', e⟩

/-- **The rank-three certificate.** -/
theorem three_le_rank_of_certificate (hn : n ≠ 0) {x₁ y₁ x₂ y₂ x₃ y₃ X₁₂ Y₁₂ : ℚ}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂) (h₃ : y₃ ^ 2 = x₃ ^ 3 - n ^ 2 * x₃)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (eX : X₁₂ = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) (eY : Y₁₂ = (y₁ - y₂) / (x₁ - x₂) * (x₁ - X₁₂) - y₁)
    (h123 : X₁₂ ≠ x₃)
    (c₁ : Cert n x₁) (c₂ : Cert n x₂) (c₃ : Cert n x₃) (c₁₂ : Cert n X₁₂)
    (c₁₃ : Cert n (((y₁ - y₃) / (x₁ - x₃)) ^ 2 - x₁ - x₃))
    (c₂₃ : Cert n (((y₂ - y₃) / (x₂ - x₃)) ^ 2 - x₂ - x₃))
    (c₁₂₃ : Cert n (((Y₁₂ - y₃) / (X₁₂ - x₃)) ^ 2 - X₁₂ - x₃)) :
    3 ≤ Module.rank ℤ (E n).Point := by
  have n₁ := nonsingular_of_y_ne h₁ hy₁
  have n₂ := nonsingular_of_y_ne h₂ hy₂
  have n₃ := nonsingular_of_y_ne h₃ hy₃
  obtain ⟨m₁₂, e₁₂⟩ := add_some_XY (h₁ := n₁) (h₂ := n₂) h12 eX eY
  obtain ⟨Y₁₃, m₁₃, e₁₃⟩ := add_some_X (h₁ := n₁) (h₂ := n₃) h13
  obtain ⟨Y₂₃, m₂₃, e₂₃⟩ := add_some_X (h₁ := n₂) (h₂ := n₃) h23
  obtain ⟨Y', m', e'⟩ := add_some_X (h₁ := m₁₂) (h₂ := n₃) h123
  refine three_le_rank_of_halving (P₁ := Affine.Point.some x₁ y₁ n₁) (P₂ := Affine.Point.some x₂ y₂ n₂)
    (P₃ := Affine.Point.some x₃ y₃ n₃) ?_
  intro ε₁ ε₂ ε₃ k₁ k₂ k₃ hne t S ht
  interval_cases ε₁ <;> interval_cases ε₂ <;> interval_cases ε₃
  · omega
  · rw [zero_nsmul, zero_nsmul, zero_add, zero_add, one_nsmul]
    exact not_two_nsmul_add_torsion hn c₃ t S ht
  · rw [zero_nsmul, zero_nsmul, zero_add, add_zero, one_nsmul]
    exact not_two_nsmul_add_torsion hn c₂ t S ht
  · rw [zero_nsmul, zero_add, one_nsmul, one_nsmul, e₂₃]
    exact not_two_nsmul_add_torsion hn c₂₃ t S ht
  · rw [zero_nsmul, zero_nsmul, add_zero, add_zero, one_nsmul]
    exact not_two_nsmul_add_torsion hn c₁ t S ht
  · rw [zero_nsmul, add_zero, one_nsmul, one_nsmul, e₁₃]
    exact not_two_nsmul_add_torsion hn c₁₃ t S ht
  · rw [zero_nsmul, add_zero, one_nsmul, one_nsmul, e₁₂]
    exact not_two_nsmul_add_torsion hn c₁₂ t S ht
  · rw [one_nsmul, one_nsmul, one_nsmul, e₁₂, e']
    exact not_two_nsmul_add_torsion hn c₁₂₃ t S ht

end CongruentNumberCurves
