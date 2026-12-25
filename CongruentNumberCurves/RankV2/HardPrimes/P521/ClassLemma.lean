/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.ExactRankShift
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Square classes from `T·S = c·R²`

Over `ℤ` (classes `±1, ±2, ±521, ±1042`) and over `ℤ[i]` (classes `u·(1+i)^a·π^b·π̄^c`,
`π = 11 + 20i`), by a descent on the size of `T`: a prime of `T` either divides `S` too (then it
divides `R` and `1042`), or divides `T` twice, or divides `c`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes.P521

/-! ## Over `ℤ` -/

def cl_KL : List ℤ := [1, -1, 2, -2, 521, -521, 1042, -1042]

/-- The square part of an integer whose prime factors are `2` and `521`, each at most squared. -/
def cl_sq (x : ℤ) : ℤ := (if (4 : ℤ) ∣ x then 2 else 1) * (if (271441 : ℤ) ∣ x then 521 else 1)

/-- The squarefree part, with sign. -/
def cl_red (x : ℤ) : ℤ := x / (cl_sq x * cl_sq x)

theorem cl_tab_red : ∀ c ∈ cl_KL, ∀ k ∈ cl_KL,
    c * k = cl_red (c * k) * cl_sq (c * k) * cl_sq (c * k) := by decide +kernel

theorem cl_tabA : ∀ p ∈ ([2, 521] : List ℤ), ∀ c ∈ cl_KL, ∀ k ∈ cl_KL, ∃ k' ∈ cl_KL,
    ∃ w ∈ ([1, 2, 521] : List ℤ), ∃ w' ∈ ([1, 2, 521] : List ℤ),
      p * k = k' * w * w ∧ p * cl_red (c * k) = cl_red (c * k') * w' * w' := by decide +kernel

theorem cl_tabC : ∀ p ∈ ([2, 521] : List ℤ), ∀ c ∈ cl_KL, p ∣ c →
    (c / p ∈ cl_KL ∧ c = p * (c / p) ∧ ∀ k ∈ cl_KL, ∃ k' ∈ cl_KL, ∃ w ∈ ([1, 2, 521] : List ℤ),
      p * k = k' * w * w ∧ cl_red (c / p * k) = cl_red (c * k')) := by decide +kernel

theorem cl_tabSF : ∀ c ∈ cl_KL, ¬(2 * 2 : ℤ) ∣ c ∧ ¬(521 * 521 : ℤ) ∣ c ∧ c ∣ 1042 := by
  decide +kernel

theorem cl_prime_of_dvd {c : ℤ} {p : ℕ} (hc : c ∈ cl_KL) (hp : p.Prime) (h : (p : ℤ) ∣ c) :
    p = 2 ∨ p = 521 := by
  have h1 : (p : ℤ) ∣ ((1042 : ℕ) : ℤ) := h.trans (by exact_mod_cast (cl_tabSF c hc).2.2)
  have h2 : p ∣ 2 * 521 := Int.natCast_dvd_natCast.mp h1
  rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3)

/-- A prime dividing `T` and `S` divides `R` (`c` is squarefree). -/
theorem cl_dvdR {c T S R : ℤ} {p : ℕ} (hc : c ∈ cl_KL) (hp : p.Prime) (hT : (p : ℤ) ∣ T)
    (hS : (p : ℤ) ∣ S) (h : T * S = c * (R * R)) : (p : ℤ) ∣ R := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_contra hR
  have h1 : IsCoprime (p : ℤ) R := (Prime.coprime_iff_not_dvd hpZ).mpr hR
  have hcR : IsCoprime ((p : ℤ) * p) (R * R) := (h1.mul_left h1).mul_right (h1.mul_left h1)
  have hd : (p : ℤ) * p ∣ c := hcR.dvd_of_dvd_mul_right (by rw [← h]; exact mul_dvd_mul hT hS)
  rcases cl_prime_of_dvd hc hp ((dvd_mul_right _ _).trans hd) with rfl | rfl
  · exact (cl_tabSF c hc).1 (by exact_mod_cast hd)
  · exact (cl_tabSF c hc).2.1 (by exact_mod_cast hd)

theorem cl_mem2 {p : ℕ} (h : p = 2 ∨ p = 521) : (p : ℤ) ∈ ([2, 521] : List ℤ) := by
  rcases h with rfl | rfl <;> simp

/-- Descent on `|T|`. -/
theorem cl_descZ : ∀ (n : ℕ) (c T S R : ℤ), c ∈ cl_KL → T.natAbs = n → T ≠ 0 →
    T * S = c * (R * R) →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ T → (p : ℤ) ∣ S → (p : ℤ) ∣ R → p = 2 ∨ p = 521) →
    ∃ κ u v : ℤ, κ ∈ cl_KL ∧ T = κ * u * u ∧ S = cl_red (c * κ) * v * v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c T S R hc hn hT h hP
  by_cases h1 : T.natAbs = 1
  · rcases Int.natAbs_eq_iff.mp h1 with h1 | h1 <;> push_cast at h1 <;> subst h1
    · have e := cl_tab_red c hc 1 (by simp [cl_KL])
      exact ⟨1, 1, cl_sq (c * 1) * R, by simp [cl_KL], by ring,
        by linear_combination h + R * R * e⟩
    · have e := cl_tab_red c hc (-1) (by simp [cl_KL])
      exact ⟨-1, 1, cl_sq (c * -1) * R, by simp [cl_KL], by ring,
        by linear_combination (-1) * h + R * R * e⟩
  · obtain ⟨p, hp, hpT⟩ := Nat.exists_prime_and_dvd h1
    have hpT' : (p : ℤ) ∣ T := Int.ofNat_dvd_left.mpr hpT
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp2 : 2 ≤ p := hp.two_le
    by_cases hpS : (p : ℤ) ∣ S
    · have hpR := cl_dvdR hc hp hpT' hpS h
      have hp3 := hP p hp hpT' hpS hpR
      obtain ⟨T', rfl⟩ := hpT'
      obtain ⟨S', rfl⟩ := hpS
      obtain ⟨R', rfl⟩ := hpR
      have h' : T' * S' = c * (R' * R') :=
        mul_left_cancel₀ (mul_ne_zero hp0 hp0) (by linear_combination h)
      have hT' : T' ≠ 0 := by rintro rfl; simp at hT
      have hlt : T'.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
        have := Int.natAbs_pos.mpr hT'
        nlinarith
      obtain ⟨κ, u, v, hκ, hu, hv⟩ := ih _ hlt c T' S' R' hc rfl hT' h'
        (fun q hq h1 h2 h3 => hP q hq (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
          (dvd_mul_of_dvd_right h3 _))
      obtain ⟨k', hk', w, -, w', -, e1, e2⟩ := cl_tabA _ (cl_mem2 hp3) c hc κ hκ
      refine ⟨k', w * u, w' * v, hk', ?_, ?_⟩
      · rw [hu]; linear_combination u * u * e1
      · rw [hv]; linear_combination v * v * e2
    · by_cases hpR : (p : ℤ) ∣ R
      · obtain ⟨R', rfl⟩ := hpR
        have hc1 : IsCoprime (p : ℤ) S := (Prime.coprime_iff_not_dvd hpZ).mpr hpS
        have hpp : (p : ℤ) * p ∣ T :=
          (hc1.mul_left hc1).dvd_of_dvd_mul_right ⟨c * (R' * R'), by rw [h]; ring⟩
        obtain ⟨T', rfl⟩ := hpp
        have h' : T' * S = c * (R' * R') :=
          mul_left_cancel₀ (mul_ne_zero hp0 hp0) (by linear_combination h)
        have hT' : T' ≠ 0 := by rintro rfl; simp at hT
        have hlt : T'.natAbs < n := by
          rw [← hn, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          have := Int.natAbs_pos.mpr hT'
          nlinarith [Nat.mul_le_mul hp2 hp2]
        obtain ⟨κ, u, v, hκ, hu, hv⟩ := ih _ hlt c T' S R' hc rfl hT' h'
          (fun q hq h1 h2 h3 => hP q hq (dvd_mul_of_dvd_right h1 _) h2
            (dvd_mul_of_dvd_right h3 _))
        exact ⟨κ, p * u, v, hκ, by rw [hu]; ring, hv⟩
      · have hpc : (p : ℤ) ∣ c := by
          have h3 : (p : ℤ) ∣ c * (R * R) := h ▸ dvd_mul_of_dvd_left hpT' S
          rcases hpZ.dvd_or_dvd h3 with h4 | h4
          · exact h4
          · exact absurd (hpZ.dvd_of_dvd_pow (n := 2) (by rw [sq]; exact h4)) hpR
        have hp3 := cl_prime_of_dvd hc hp hpc
        obtain ⟨hc', hceq, htab⟩ := cl_tabC _ (cl_mem2 hp3) c hc hpc
        obtain ⟨T', rfl⟩ := hpT'
        have h' : T' * S = c / p * (R * R) :=
          mul_left_cancel₀ hp0 (by linear_combination h + R * R * hceq)
        have hT' : T' ≠ 0 := by rintro rfl; simp at hT
        have hlt : T'.natAbs < n := by
          rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
          have := Int.natAbs_pos.mpr hT'
          nlinarith
        obtain ⟨κ, u, v, hκ, hu, hv⟩ := ih _ hlt (c / p) T' S R hc' rfl hT' h'
          (fun q hq h1 h2 h3 => hP q hq (dvd_mul_of_dvd_right h1 _) h2 h3)
        obtain ⟨k', hk', w, -, e1, e2⟩ := htab κ hκ
        exact ⟨k', w * u, v, hk', by rw [hu]; linear_combination u * u * e1, by rw [hv, e2]⟩

/-- **Square class over `ℤ`.** -/
theorem classZ {c T S R : ℤ} (hc : c ∈ cl_KL) (hT : T ≠ 0) (h : T * S = c * (R * R))
    (hP : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ T → (p : ℤ) ∣ S → (p : ℤ) ∣ R → p = 2 ∨ p = 521) :
    ∃ κ u v : ℤ, κ ∈ cl_KL ∧ T = κ * u * u ∧ S = cl_red (c * κ) * v * v :=
  cl_descZ _ c T S R hc rfl hT h hP



/-! ## Over `ℤ[i]`

A class is `cl_kg x = iᵘ·(1+i)^a·π^b·π̄^c` for `x = (u, a, b, c) : clCV`. -/

abbrev clEB := Bool × Bool × Bool
abbrev clCV := Fin 4 × clEB

/-- `iᵘ`. -/
def cl_ug : Fin 4 → GaussianInt
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | 3 => ⟨0, -1⟩

/-- `1 + i`, `π = 11 + 20i`, `π̄ = 11 − 20i`. -/
def cl_qg : Fin 3 → GaussianInt
  | 0 => ⟨1, 1⟩
  | 1 => ⟨11, 20⟩
  | 2 => ⟨11, -20⟩

def cl_exb : Fin 3 → clEB → Bool
  | 0, b => b.1
  | 1, b => b.2.1
  | 2, b => b.2.2

def cl_togb : Fin 3 → clEB → clEB
  | 0, b => (!b.1, b.2)
  | 1, b => (b.1, !b.2.1, b.2.2)
  | 2, b => (b.1, b.2.1, !b.2.2)

def cl_xorb (a b : clEB) : clEB := (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)

def cl_kb (b : clEB) : GaussianInt :=
  (if b.1 then cl_qg 0 else 1) * (if b.2.1 then cl_qg 1 else 1) * (if b.2.2 then cl_qg 2 else 1)

def cl_wb (j : Fin 3) (b : clEB) : GaussianInt := if cl_exb j b then cl_qg j else 1

/-- The class `iᵘ·(1+i)^a·π^b·π̄^c`. -/
def cl_kg (x : clCV) : GaussianInt := cl_ug x.1 * cl_kb x.2

def cl_ex (j : Fin 3) (x : clCV) : Bool := cl_exb j x.2
def cl_wg (j : Fin 3) (x : clCV) : GaussianInt := cl_wb j x.2

/-- The class of `iᵛ·q_j·cl_kg x`. -/
def cl_step (v : Fin 4) (j : Fin 3) (x : clCV) : clCV := (v + x.1, cl_togb j x.2)

/-- The class of `cl_kg c · cl_kg x` (squarefree part). -/
def cl_redG (c x : clCV) : clCV := (c.1 + x.1, cl_xorb c.2 x.2)

/-- `cl_kg c / (iᵛ·q_j)` when `q_j ∣ cl_kg c`. -/
def cl_clr (v : Fin 4) (j : Fin 3) (c : clCV) : clCV := (c.1 - v, cl_togb j c.2)

theorem cl_ug_add : ∀ u w : Fin 4, cl_ug (u + w) = cl_ug u * cl_ug w := by decide +kernel
theorem cl_ug_inv : ∀ u : Fin 4, cl_ug u * cl_ug (-u) = 1 := by decide +kernel
theorem cl_kb_one : cl_kb (false, false, false) = 1 := by decide +kernel
theorem cl_xorb_zero : ∀ b : clEB, cl_xorb b (false, false, false) = b := by decide +kernel
theorem cl_xt : ∀ j : Fin 3, ∀ a b : clEB, cl_xorb a (cl_togb j b) = cl_togb j (cl_xorb a b) := by decide +kernel
theorem cl_xt' : ∀ j : Fin 3, ∀ a b : clEB, cl_xorb a (cl_togb j b) = cl_xorb (cl_togb j a) b := by decide +kernel
theorem cl_kb1 : ∀ j : Fin 3, ∀ b : clEB, cl_qg j * cl_kb b = cl_kb (cl_togb j b) * cl_wb j b * cl_wb j b := by
  decide +kernel
theorem cl_kb2 : ∀ j : Fin 3, ∀ b : clEB, cl_exb j b = true →
    cl_kb b = cl_qg j * cl_kb (cl_togb j b) ∧ cl_exb j (cl_togb j b) = false := by decide +kernel
theorem cl_tabUU : ∀ v : Fin 4, cl_ug (v + v) * cl_ug (-v) * cl_ug (-v) = 1 := by decide +kernel
theorem cl_tabEq : ∀ v v' : Fin 4, ∀ j k : Fin 3, cl_ug v * cl_qg j = cl_ug v' * cl_qg k → j = k := by
  decide +kernel
theorem cl_2p : (1042 : GaussianInt) = cl_kg (3, true, true, true) * cl_qg 0 := by decide +kernel
theorem cl_cs : cl_kg (0, true, false, true) = ⟨31, -9⟩ ∧ cl_kg (2, true, true, false) = ⟨9, -31⟩ ∧
    cl_kg (3, true, false, false) = ⟨1, -1⟩ := by decide +kernel
theorem cl_qnorm : ∀ j : Fin 3, (cl_qg j).norm.natAbs = 2 ∨ (cl_qg j).norm.natAbs = 521 := by
  decide +kernel

theorem cl_kg_unit (u : Fin 4) : cl_kg (u, false, false, false) = cl_ug u := by
  simp only [cl_kg, cl_kb_one, mul_one]

theorem cl_red_unit (c : clCV) (u : Fin 4) : cl_kg (cl_redG c (u, false, false, false)) = cl_kg c * cl_ug u := by
  simp only [cl_kg, cl_redG, cl_xorb_zero, cl_ug_add]; ring

theorem cl_tabU (u : Fin 4) (x : clCV) : cl_kg (u + x.1, x.2) = cl_ug u * cl_kg x := by
  simp only [cl_kg, cl_ug_add]; ring

theorem cl_tab1 (v : Fin 4) (j : Fin 3) (x : clCV) :
    cl_ug v * cl_qg j * cl_kg x = cl_kg (cl_step v j x) * cl_wg j x * cl_wg j x := by
  simp only [cl_kg, cl_step, cl_wg, cl_ug_add]
  linear_combination cl_ug v * cl_ug x.1 * cl_kb1 j x.2

theorem cl_tab2 (v : Fin 4) (j : Fin 3) (c x : clCV) :
    cl_redG c (cl_step v j x) = cl_step v j (cl_redG c x) := by
  simp only [cl_redG, cl_step, cl_xt, add_left_comm c.1 v x.1]

theorem cl_tab3a (v : Fin 4) (j : Fin 3) (c : clCV) (hj : cl_ex j c = true) :
    cl_kg c = cl_ug v * cl_qg j * cl_kg (cl_clr v j c) ∧ cl_ex j (cl_clr v j c) = false := by
  obtain ⟨e1, e2⟩ := cl_kb2 j c.2 hj
  refine ⟨?_, e2⟩
  have hu : cl_ug c.1 = cl_ug v * cl_ug (c.1 - v) := by rw [← cl_ug_add, add_sub_cancel]
  simp only [cl_kg, cl_clr]
  rw [e1, hu]; ring

theorem cl_tab3 (v : Fin 4) (j : Fin 3) (c x : clCV) :
    cl_kg (cl_redG (cl_clr v j c) x) = cl_kg (cl_redG c (cl_step v j x)) * cl_ug (-v) * cl_ug (-v) := by
  have h1 : cl_redG c (cl_step v j x) = (v + v + (cl_redG (cl_clr v j c) x).1, (cl_redG (cl_clr v j c) x).2) := by
    simp only [cl_redG, cl_step, cl_clr, cl_xt']
    congr 1
    abel
  rw [h1, cl_tabU]
  linear_combination (-cl_kg (cl_redG (cl_clr v j c) x)) * cl_tabUU v

theorem cl_unit {z : GaussianInt} (hz : IsUnit z) : ∃ v : Fin 4, z = cl_ug v := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mpr hz
  obtain ⟨a, b⟩ := z
  rw [Zsqrtd.norm_def] at hn
  simp only at hn
  have h2 : a * a ≤ 1 := by nlinarith [mul_self_nonneg b]
  have h3 : b * b ≤ 1 := by nlinarith [mul_self_nonneg a]
  have ha : -1 ≤ a := by nlinarith
  have ha' : a ≤ 1 := by nlinarith
  have hb : -1 ≤ b := by nlinarith
  have hb' : b ≤ 1 := by nlinarith
  interval_cases a <;> interval_cases b <;> (try norm_num at hn) <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

theorem cl_isUnit_ug (u : Fin 4) : IsUnit (cl_ug u) := 
  ⟨⟨cl_ug u, cl_ug (-u), cl_ug_inv u, by rw [mul_comm]; exact cl_ug_inv u⟩, rfl⟩

theorem cl_irr_of_norm {z : GaussianInt} (h : z.norm.natAbs.Prime) : Irreducible z := by
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff] at hu
    rw [hu] at h
    exact Nat.not_prime_one h
  · have h1 := congrArg (fun w : GaussianInt => w.norm.natAbs) hab
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul] at h1
    rw [h1] at h
    rcases Nat.prime_mul_iff.mp h with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h2)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h2)

theorem cl_irr (j : Fin 3) : Irreducible (cl_qg j) := by
  apply cl_irr_of_norm
  rcases cl_qnorm j with h | h <;> rw [h] <;> norm_num

theorem cl_assoc {p : GaussianInt} (hp : Prime p) {j : Fin 3} (h : p ∣ cl_qg j) :
    ∃ v : Fin 4, p = cl_ug v * cl_qg j := by
  obtain ⟨w, hw⟩ := (hp.irreducible.associated_of_dvd (cl_irr j) h).symm
  obtain ⟨v, hv⟩ := cl_unit w.isUnit
  exact ⟨v, by rw [← hw, hv, mul_comm]⟩

theorem cl_prime_kg {p : GaussianInt} (hp : Prime p) (c : clCV) (h : p ∣ cl_kg c) :
    ∃ (v : Fin 4) (j : Fin 3), p = cl_ug v * cl_qg j ∧ cl_ex j c = true := by
  obtain ⟨u, a, b, d⟩ := c
  simp only [cl_kg, cl_kb] at h
  rcases hp.dvd_or_dvd h with h0 | h
  · exact absurd (isUnit_of_dvd_unit h0 (cl_isUnit_ug u)) hp.not_isUnit
  rcases hp.dvd_or_dvd h with h | h3
  · rcases hp.dvd_or_dvd h with h1 | h2
    · cases a
      · exact absurd (isUnit_of_dvd_one (by simpa using h1)) hp.not_isUnit
      · obtain ⟨v, hv⟩ := cl_assoc hp (j := 0) (by simpa using h1)
        exact ⟨v, 0, hv, rfl⟩
    · cases b
      · exact absurd (isUnit_of_dvd_one (by simpa using h2)) hp.not_isUnit
      · obtain ⟨v, hv⟩ := cl_assoc hp (j := 1) (by simpa using h2)
        exact ⟨v, 1, hv, rfl⟩
  · cases d
    · exact absurd (isUnit_of_dvd_one (by simpa using h3)) hp.not_isUnit
    · obtain ⟨v, hv⟩ := cl_assoc hp (j := 2) (by simpa using h3)
      exact ⟨v, 2, hv, rfl⟩

theorem cl_prime_2p {p : GaussianInt} (hp : Prime p) (h : p ∣ (1042 : GaussianInt)) :
    ∃ (v : Fin 4) (j : Fin 3), p = cl_ug v * cl_qg j := by
  rw [cl_2p] at h
  rcases hp.dvd_or_dvd h with h | h
  · obtain ⟨v, j, hv, -⟩ := cl_prime_kg hp _ h
    exact ⟨v, j, hv⟩
  · obtain ⟨v, hv⟩ := cl_assoc hp h
    exact ⟨v, 0, hv⟩

/-- `cl_kg c` is squarefree. -/
theorem cl_sqfree {p : GaussianInt} (hp : Prime p) (c : clCV) (h : p * p ∣ cl_kg c) : False := by
  obtain ⟨v, j, hpv, hj⟩ := cl_prime_kg hp c ((dvd_mul_right p p).trans h)
  obtain ⟨e, he⟩ := cl_tab3a v j c hj
  rw [e, ← hpv] at h
  have h2 : p ∣ cl_kg (cl_clr v j c) := (mul_dvd_mul_iff_left hp.ne_zero).mp h
  obtain ⟨v', k, hpk, hk⟩ := cl_prime_kg hp _ h2
  have := cl_tabEq v v' j k (hpv.symm.trans hpk)
  subst this
  rw [he] at hk
  exact Bool.false_ne_true hk

theorem cl_norm_lt {p T' : GaussianInt} (hp : ¬IsUnit p) (hp0 : p ≠ 0) (hT : T' ≠ 0) :
    T'.norm.natAbs < (p * T').norm.natAbs := by
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  have h1 : p.norm.natAbs ≠ 1 := fun h => hp (Zsqrtd.norm_eq_one_iff.mp h)
  have h0 : p.norm.natAbs ≠ 0 := fun h => hp0 (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp h))
  have h2 : T'.norm.natAbs ≠ 0 := fun h => hT (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp h))
  have : 2 ≤ p.norm.natAbs := by omega
  have := Nat.pos_of_ne_zero h2
  nlinarith

/-- Descent on the norm of `T`. -/
theorem cl_descG : ∀ (n : ℕ) (c : clCV) (T S R : GaussianInt), T.norm.natAbs = n → T ≠ 0 →
    T * S = cl_kg c * (R * R) →
    (∀ p : GaussianInt, Prime p → p ∣ T → p ∣ S → p ∣ R → p ∣ (1042 : GaussianInt)) →
    ∃ (x : clCV) (γ δ : GaussianInt), T = cl_kg x * γ * γ ∧ S = cl_kg (cl_redG c x) * δ * δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c T S R hn hT h hP
  by_cases hU : IsUnit T
  · obtain ⟨u, rfl⟩ := cl_unit hU
    refine ⟨(u, false, false, false), 1, cl_ug (-u) * R, by rw [cl_kg_unit]; ring, ?_⟩
    rw [cl_red_unit]
    linear_combination (-S - cl_kg c * R * R * cl_ug (-u)) * cl_ug_inv u + cl_ug (-u) * h
  · obtain ⟨p, hirr, hpT⟩ := WfDvdMonoid.exists_irreducible_factor hU hT
    have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hp0 : p ≠ 0 := hp.ne_zero
    by_cases hpS : p ∣ S
    · have hpR : p ∣ R := by
        by_contra hR
        have h1 : IsCoprime p R := (Prime.coprime_iff_not_dvd hp).mpr hR
        have hcR : IsCoprime (p * p) (R * R) := (h1.mul_left h1).mul_right (h1.mul_left h1)
        exact cl_sqfree hp c (hcR.dvd_of_dvd_mul_right (by rw [← h]; exact mul_dvd_mul hpT hpS))
      obtain ⟨v, j, rfl⟩ := cl_prime_2p hp (hP _ hp hpT hpS hpR)
      obtain ⟨T', rfl⟩ := hpT
      obtain ⟨S', rfl⟩ := hpS
      obtain ⟨R', rfl⟩ := hpR
      have h' : T' * S' = cl_kg c * (R' * R') :=
        mul_left_cancel₀ (mul_ne_zero hp0 hp0) (by linear_combination h)
      have hT' : T' ≠ 0 := by rintro rfl; simp at hT
      have hlt : T'.norm.natAbs < n := by rw [← hn]; exact cl_norm_lt hp.not_isUnit hp0 hT'
      obtain ⟨x, γ, δ, hγ, hδ⟩ := ih _ hlt c T' S' R' rfl hT' h'
        (fun q hq h1 h2 h3 => hP q hq (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
          (dvd_mul_of_dvd_right h3 _))
      refine ⟨cl_step v j x, cl_wg j x * γ, cl_wg j (cl_redG c x) * δ, ?_, ?_⟩
      · rw [hγ]; linear_combination γ * γ * cl_tab1 v j x
      · rw [hδ, cl_tab2]; linear_combination δ * δ * cl_tab1 v j (cl_redG c x)
    · by_cases hpR : p ∣ R
      · obtain ⟨R', rfl⟩ := hpR
        have hc1 : IsCoprime p S := (Prime.coprime_iff_not_dvd hp).mpr hpS
        have hpp : p * p ∣ T :=
          (hc1.mul_left hc1).dvd_of_dvd_mul_right ⟨cl_kg c * (R' * R'), by rw [h]; ring⟩
        obtain ⟨T', rfl⟩ := hpp
        have h' : T' * S = cl_kg c * (R' * R') :=
          mul_left_cancel₀ (mul_ne_zero hp0 hp0) (by linear_combination h)
        have hT' : T' ≠ 0 := by rintro rfl; simp at hT
        have hlt : T'.norm.natAbs < n := by
          rw [← hn]
          exact cl_norm_lt (fun hu => hp.not_isUnit (isUnit_of_mul_isUnit_left hu))
            (mul_ne_zero hp0 hp0) hT'
        obtain ⟨x, γ, δ, hγ, hδ⟩ := ih _ hlt c T' S R' rfl hT' h'
          (fun q hq h1 h2 h3 => hP q hq (dvd_mul_of_dvd_right h1 _) h2
            (dvd_mul_of_dvd_right h3 _))
        exact ⟨x, p * γ, δ, by rw [hγ]; ring, hδ⟩
      · have hpc : p ∣ cl_kg c := by
          have h3 : p ∣ cl_kg c * (R * R) := h ▸ dvd_mul_of_dvd_left hpT S
          rcases hp.dvd_or_dvd h3 with h4 | h4
          · exact h4
          · exact absurd (hp.dvd_of_dvd_pow (n := 2) (by rw [sq]; exact h4)) hpR
        obtain ⟨v, j, rfl, hj⟩ := cl_prime_kg hp c hpc
        obtain ⟨e, -⟩ := cl_tab3a v j c hj
        obtain ⟨T', rfl⟩ := hpT
        have h' : T' * S = cl_kg (cl_clr v j c) * (R * R) :=
          mul_left_cancel₀ hp0 (by linear_combination h + R * R * e)
        have hT' : T' ≠ 0 := by rintro rfl; simp at hT
        have hlt : T'.norm.natAbs < n := by rw [← hn]; exact cl_norm_lt hp.not_isUnit hp0 hT'
        obtain ⟨x, γ, δ, hγ, hδ⟩ := ih _ hlt (cl_clr v j c) T' S R rfl hT' h'
          (fun q hq h1 h2 h3 => hP q hq (dvd_mul_of_dvd_right h1 _) h2 h3)
        refine ⟨cl_step v j x, cl_wg j x * γ, cl_ug (-v) * δ, ?_, ?_⟩
        · rw [hγ]; linear_combination γ * γ * cl_tab1 v j x
        · rw [hδ, cl_tab3 v j c x]; ring

/-- **Square class over `ℤ[i]`.** -/
theorem classG {c : clCV} {T S R : GaussianInt} (hT : T ≠ 0) (h : T * S = cl_kg c * (R * R))
    (hP : ∀ p : GaussianInt, Prime p → p ∣ T → p ∣ S → p ∣ R → p ∣ (1042 : GaussianInt)) :
    ∃ (x : clCV) (γ δ : GaussianInt), T = cl_kg x * γ * γ ∧ S = cl_kg (cl_redG c x) * δ * δ :=
  cl_descG _ c T S R rfl hT h hP


/-! ## Primes of a cone -/

/-- Rational cones: a prime dividing `T`, `S`, `R` is `2` or `521`. -/
theorem cd_genZ {a b T S R D : ℤ} (hab : IsCoprime a b) {k : ℕ} (hk : D ∣ 1042 ^ k)
    (ha : ∃ x y z : ℤ, D * a = x * T + y * S + z * R)
    (hb : ∃ x y z : ℤ, D * b = x * T + y * S + z * R) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ T → (p : ℤ) ∣ S → (p : ℤ) ∣ R → p = 2 ∨ p = 521 := by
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
  have h226 : (p : ℤ) ∣ ((1042 : ℕ) : ℤ) := by
    have := hpz.dvd_of_dvd_pow (hD.trans hk)
    exact_mod_cast this
  have hn : p ∣ 1042 := Int.natCast_dvd_natCast.mp h226
  have hmem : p ∈ Nat.divisors 1042 := Nat.mem_divisors.mpr ⟨hn, by norm_num⟩
  rw [show Nat.divisors 1042 = {1, 2, 521, 1042} from by decide +kernel] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact absurd hp Nat.not_prime_one
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hp (by norm_num)

/-- Gaussian cones: a prime dividing `T`, `S`, `R` divides `1042`. -/
theorem cd_genG {M e : ℤ} (hMe : IsCoprime M e) {T S R D : GaussianInt}
    (hk : D ∣ (1042 : GaussianInt) * 1042)
    (hM : ∃ x y z : GaussianInt, D * M = x * T + y * S + z * R)
    (he : ∃ x y z : GaussianInt, D * e = x * T + y * S + z * R) :
    ∀ p : GaussianInt, Prime p → p ∣ T → p ∣ S → p ∣ R → p ∣ (1042 : GaussianInt) := by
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

/-- Gaussian cones, `det ∣ 1042 ^ k`: a prime dividing `T`, `S`, `R` divides `1042`. -/
theorem cd_genGk {M e : ℤ} (hMe : IsCoprime M e) {T S R D : GaussianInt} {k : ℕ}
    (hk : D ∣ (1042 : GaussianInt) ^ k)
    (hM : ∃ x y z : GaussianInt, D * M = x * T + y * S + z * R)
    (he : ∃ x y z : GaussianInt, D * e = x * T + y * S + z * R) :
    ∀ p : GaussianInt, Prime p → p ∣ T → p ∣ S → p ∣ R → p ∣ (1042 : GaussianInt) := by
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
  exact hp.dvd_of_dvd_pow (hD.trans hk)

end CongruentNumberCurves.RankV2.HardPrimes.P521
