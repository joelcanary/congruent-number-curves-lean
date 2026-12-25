"""Writes HardPrimes/P<p>/ClassLemmaQ.lean: square classes over {2, p, q} for a prime p with a third prime q.
Usage: python gen_cl3.py p q"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.normpath(os.path.join(HERE, "..", "..")); DATA = os.path.join(HERE, "data")
import sys, os
p = int(sys.argv[1]); q = int(sys.argv[2])
def rep(n):
    for x in range(1, int(n**.5) + 1):
        y2 = n - x*x; y = int(round(y2**.5))
        if y*y == y2 and y > 0 and x % 2 == 1 and y % 2 == 0: return (x, y)
rp, sp = rep(p); rq, sq = rep(q)
N = 2*p*q
KL = []
for m in (1, 2, p, 2*p, q, 2*q, p*q, 2*p*q): KL += [m, -m]
NS = f"CongruentNumberCurves.RankV2.HardPrimes.P{p}.Q"
F5 = "false, false, false, false, false"
T5 = "true, true, true, true, true"
src = f'''/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.ExactRankShift
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Square classes from `T·S = c·R²` with a third prime `{q}` (written by `gen_cl3.py`)

Over `ℤ` (classes `±2^a·{p}^b·{q}^c`) and over `ℤ[i]` (classes `u·(1+i)^a·π^b·π̄^c·ρ^d·ρ̄^e`, `π = {rp} + {sp}i`,
`ρ = {rq} + {sq}i`), by a descent on the size of `T`: a prime of `T` either divides `S` too (then it divides `R` and
`{N}`), or divides `T` twice, or divides `c`.
-/

@[expose] public section

namespace {NS}

/-! ## Over `ℤ` -/

def cl_KL : List ℤ := [{", ".join(str(k) for k in KL)}]

/-- The square part of an integer whose prime factors are `2`, `{p}` and `{q}`, each at most squared. -/
def cl_sq (x : ℤ) : ℤ :=
  (if (4 : ℤ) ∣ x then 2 else 1) * (if ({p*p} : ℤ) ∣ x then {p} else 1) * (if ({q*q} : ℤ) ∣ x then {q} else 1)

/-- The squarefree part, with sign. -/
def cl_red (x : ℤ) : ℤ := x / (cl_sq x * cl_sq x)

theorem cl_tab_red : ∀ c ∈ cl_KL, ∀ k ∈ cl_KL,
    c * k = cl_red (c * k) * cl_sq (c * k) * cl_sq (c * k) := by decide +kernel

theorem cl_tabA : ∀ p ∈ ([2, {p}, {q}] : List ℤ), ∀ c ∈ cl_KL, ∀ k ∈ cl_KL, ∃ k' ∈ cl_KL,
    ∃ w ∈ ([1, 2, {p}, {q}] : List ℤ), ∃ w' ∈ ([1, 2, {p}, {q}] : List ℤ),
      p * k = k' * w * w ∧ p * cl_red (c * k) = cl_red (c * k') * w' * w' := by decide +kernel

theorem cl_tabC : ∀ p ∈ ([2, {p}, {q}] : List ℤ), ∀ c ∈ cl_KL, p ∣ c →
    (c / p ∈ cl_KL ∧ c = p * (c / p) ∧ ∀ k ∈ cl_KL, ∃ k' ∈ cl_KL, ∃ w ∈ ([1, 2, {p}, {q}] : List ℤ),
      p * k = k' * w * w ∧ cl_red (c / p * k) = cl_red (c * k')) := by decide +kernel

theorem cl_tabSF : ∀ c ∈ cl_KL, ¬(2 * 2 : ℤ) ∣ c ∧ ¬({p} * {p} : ℤ) ∣ c ∧ ¬({q} * {q} : ℤ) ∣ c ∧ c ∣ {N} := by
  decide +kernel

theorem cl_prime3 {{p : ℕ}} (hp : p.Prime) (h : p ∣ {N}) : p = 2 ∨ p = {p} ∨ p = {q} := by
  rw [show ({N} : ℕ) = 2 * {p} * {q} from rfl] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h3 | h3
  · rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h4))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3))

theorem cl_prime_of_dvd {{c : ℤ}} {{p : ℕ}} (hc : c ∈ cl_KL) (hp : p.Prime) (h : (p : ℤ) ∣ c) :
    p = 2 ∨ p = {p} ∨ p = {q} := by
  have h1 : (p : ℤ) ∣ (({N} : ℕ) : ℤ) := h.trans (by exact_mod_cast (cl_tabSF c hc).2.2.2)
  exact cl_prime3 hp (Int.natCast_dvd_natCast.mp h1)

/-- A prime dividing `T` and `S` divides `R` (`c` is squarefree). -/
theorem cl_dvdR {{c T S R : ℤ}} {{p : ℕ}} (hc : c ∈ cl_KL) (hp : p.Prime) (hT : (p : ℤ) ∣ T)
    (hS : (p : ℤ) ∣ S) (h : T * S = c * (R * R)) : (p : ℤ) ∣ R := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_contra hR
  have h1 : IsCoprime (p : ℤ) R := (Prime.coprime_iff_not_dvd hpZ).mpr hR
  have hcR : IsCoprime ((p : ℤ) * p) (R * R) := (h1.mul_left h1).mul_right (h1.mul_left h1)
  have hd : (p : ℤ) * p ∣ c := hcR.dvd_of_dvd_mul_right (by rw [← h]; exact mul_dvd_mul hT hS)
  rcases cl_prime_of_dvd hc hp ((dvd_mul_right _ _).trans hd) with rfl | rfl | rfl
  · exact (cl_tabSF c hc).1 (by exact_mod_cast hd)
  · exact (cl_tabSF c hc).2.1 (by exact_mod_cast hd)
  · exact (cl_tabSF c hc).2.2.1 (by exact_mod_cast hd)

theorem cl_mem2 {{p : ℕ}} (h : p = 2 ∨ p = {p} ∨ p = {q}) : (p : ℤ) ∈ ([2, {p}, {q}] : List ℤ) := by
  rcases h with rfl | rfl | rfl <;> simp
'''
import re
SRC = REPO + "/CongruentNumberCurves/RankV2/Rank113/ClassLemma.lean"
cl = open(SRC).read()
# the rational descent and classZ, as for 113 except for the disjunction of primes
a = cl.index("/-- Descent on `|T|`. -/"); b = cl.index("/-! ## Over `ℤ[i]`")
desc = cl[a:b].replace("p = 2 ∨ p = 113", f"p = 2 ∨ p = {p} ∨ p = {q}")
assert "113" not in desc and "226" not in desc, desc
src += "\n" + desc
src += f'''/-! ## Over `ℤ[i]`

A class is `cl_kg x = iᵘ·(1+i)^a·π^b·π̄^c·ρ^d·ρ̄^e` for `x = (u, a, b, c, d, e) : clCV`. -/

abbrev clEB := Bool × Bool × Bool × Bool × Bool
abbrev clCV := Fin 4 × clEB

/-- `iᵘ`. -/
def cl_ug : Fin 4 → GaussianInt
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | 3 => ⟨0, -1⟩

/-- `1 + i`, `π = {rp} + {sp}i`, `π̄`, `ρ = {rq} + {sq}i`, `ρ̄`. -/
def cl_qg : Fin 5 → GaussianInt
  | 0 => ⟨1, 1⟩
  | 1 => ⟨{rp}, {sp}⟩
  | 2 => ⟨{rp}, -{sp}⟩
  | 3 => ⟨{rq}, {sq}⟩
  | 4 => ⟨{rq}, -{sq}⟩

def cl_exb : Fin 5 → clEB → Bool
  | 0, b => b.1
  | 1, b => b.2.1
  | 2, b => b.2.2.1
  | 3, b => b.2.2.2.1
  | 4, b => b.2.2.2.2

def cl_togb : Fin 5 → clEB → clEB
  | 0, b => (!b.1, b.2)
  | 1, b => (b.1, !b.2.1, b.2.2)
  | 2, b => (b.1, b.2.1, !b.2.2.1, b.2.2.2)
  | 3, b => (b.1, b.2.1, b.2.2.1, !b.2.2.2.1, b.2.2.2.2)
  | 4, b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, !b.2.2.2.2)

def cl_xorb (a b : clEB) : clEB :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2.1 b.2.2.1, xor a.2.2.2.1 b.2.2.2.1, xor a.2.2.2.2 b.2.2.2.2)

def cl_kb (b : clEB) : GaussianInt :=
  (if b.1 then cl_qg 0 else 1) * (if b.2.1 then cl_qg 1 else 1) * (if b.2.2.1 then cl_qg 2 else 1) *
    (if b.2.2.2.1 then cl_qg 3 else 1) * (if b.2.2.2.2 then cl_qg 4 else 1)

def cl_wb (j : Fin 5) (b : clEB) : GaussianInt := if cl_exb j b then cl_qg j else 1

/-- The class `iᵘ·(1+i)^a·π^b·π̄^c·ρ^d·ρ̄^e`. -/
def cl_kg (x : clCV) : GaussianInt := cl_ug x.1 * cl_kb x.2

def cl_ex (j : Fin 5) (x : clCV) : Bool := cl_exb j x.2
def cl_wg (j : Fin 5) (x : clCV) : GaussianInt := cl_wb j x.2

/-- The class of `iᵛ·q_j·cl_kg x`. -/
def cl_step (v : Fin 4) (j : Fin 5) (x : clCV) : clCV := (v + x.1, cl_togb j x.2)

/-- The class of `cl_kg c · cl_kg x` (squarefree part). -/
def cl_redG (c x : clCV) : clCV := (c.1 + x.1, cl_xorb c.2 x.2)

/-- `cl_kg c / (iᵛ·q_j)` when `q_j ∣ cl_kg c`. -/
def cl_clr (v : Fin 4) (j : Fin 5) (c : clCV) : clCV := (c.1 - v, cl_togb j c.2)

theorem cl_ug_add : ∀ u w : Fin 4, cl_ug (u + w) = cl_ug u * cl_ug w := by decide +kernel
theorem cl_ug_inv : ∀ u : Fin 4, cl_ug u * cl_ug (-u) = 1 := by decide +kernel
theorem cl_kb_one : cl_kb ({F5}) = 1 := by decide +kernel
theorem cl_xorb_zero : ∀ b : clEB, cl_xorb b ({F5}) = b := by decide +kernel
theorem cl_xt : ∀ j : Fin 5, ∀ a b : clEB, cl_xorb a (cl_togb j b) = cl_togb j (cl_xorb a b) := by decide +kernel
theorem cl_xt' : ∀ j : Fin 5, ∀ a b : clEB, cl_xorb a (cl_togb j b) = cl_xorb (cl_togb j a) b := by decide +kernel
theorem cl_kb1 : ∀ j : Fin 5, ∀ b : clEB, cl_qg j * cl_kb b = cl_kb (cl_togb j b) * cl_wb j b * cl_wb j b := by
  decide +kernel
theorem cl_kb2 : ∀ j : Fin 5, ∀ b : clEB, cl_exb j b = true →
    cl_kb b = cl_qg j * cl_kb (cl_togb j b) ∧ cl_exb j (cl_togb j b) = false := by decide +kernel
theorem cl_tabUU : ∀ v : Fin 4, cl_ug (v + v) * cl_ug (-v) * cl_ug (-v) = 1 := by decide +kernel
theorem cl_tabEq : ∀ v v' : Fin 4, ∀ j k : Fin 5, cl_ug v * cl_qg j = cl_ug v' * cl_qg k → j = k := by
  decide +kernel
theorem cl_N : ({N} : GaussianInt) = cl_kg (3, {T5}) * cl_qg 0 := by decide +kernel
theorem cl_qnorm : ∀ j : Fin 5, (cl_qg j).norm.natAbs = 2 ∨ (cl_qg j).norm.natAbs = {p} ∨
    (cl_qg j).norm.natAbs = {q} := by
  decide +kernel

theorem cl_kg_unit (u : Fin 4) : cl_kg (u, {F5}) = cl_ug u := by
  simp only [cl_kg, cl_kb_one, mul_one]

theorem cl_red_unit (c : clCV) (u : Fin 4) : cl_kg (cl_redG c (u, {F5})) = cl_kg c * cl_ug u := by
  simp only [cl_kg, cl_redG, cl_xorb_zero, cl_ug_add]; ring
'''
# from 113: cl_tabU ... cl_assoc, generic except for Fin 3
a = cl.index("theorem cl_tabU "); b = cl.index("theorem cl_prime_kg ")
mid = cl[a:b].replace("Fin 3", "Fin 5")
mid = mid.replace("  rcases cl_qnorm j with h | h <;> rw [h] <;> norm_num", "  rcases cl_qnorm j with h | h | h <;> rw [h] <;> norm_num")
assert "113" not in mid and "226" not in mid
src += "\n" + mid
src += f'''theorem cl_pick {{p : GaussianInt}} (hp : Prime p) (j : Fin 5) (b : Bool) (h : p ∣ if b then cl_qg j else 1) :
    ∃ v : Fin 4, p = cl_ug v * cl_qg j ∧ b = true := by
  cases b
  · exact absurd (isUnit_of_dvd_one (by simpa using h)) hp.not_isUnit
  · obtain ⟨v, hv⟩ := cl_assoc hp (j := j) (by simpa using h)
    exact ⟨v, hv, rfl⟩

theorem cl_prime_kg {{p : GaussianInt}} (hp : Prime p) (c : clCV) (h : p ∣ cl_kg c) :
    ∃ (v : Fin 4) (j : Fin 5), p = cl_ug v * cl_qg j ∧ cl_ex j c = true := by
  obtain ⟨u, a, b, d, f, g⟩ := c
  simp only [cl_kg, cl_kb] at h
  rcases hp.dvd_or_dvd h with h0 | h
  · exact absurd (isUnit_of_dvd_unit h0 (cl_isUnit_ug u)) hp.not_isUnit
  rcases hp.dvd_or_dvd h with h | h5
  · rcases hp.dvd_or_dvd h with h | h4
    · rcases hp.dvd_or_dvd h with h | h3
      · rcases hp.dvd_or_dvd h with h1 | h2
        · obtain ⟨v, hv, rfl⟩ := cl_pick hp 0 a h1
          exact ⟨v, 0, hv, rfl⟩
        · obtain ⟨v, hv, rfl⟩ := cl_pick hp 1 b h2
          exact ⟨v, 1, hv, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := cl_pick hp 2 d h3
        exact ⟨v, 2, hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := cl_pick hp 3 f h4
      exact ⟨v, 3, hv, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := cl_pick hp 4 g h5
    exact ⟨v, 4, hv, rfl⟩

theorem cl_prime_N {{p : GaussianInt}} (hp : Prime p) (h : p ∣ ({N} : GaussianInt)) :
    ∃ (v : Fin 4) (j : Fin 5), p = cl_ug v * cl_qg j := by
  rw [cl_N] at h
  rcases hp.dvd_or_dvd h with h | h
  · obtain ⟨v, j, hv, -⟩ := cl_prime_kg hp _ h
    exact ⟨v, j, hv⟩
  · obtain ⟨v, hv⟩ := cl_assoc hp h
    exact ⟨v, 0, hv⟩
'''
a = cl.index("/-- `cl_kg c` is squarefree. -/"); b = cl.index("\nend CongruentNumberCurves.RankV2.Class113")
rest = cl[a:b].replace("Fin 3", "Fin 5").replace("cl_prime_226", "cl_prime_N").replace("(226 : GaussianInt)", f"({N} : GaussianInt)")
rest = rest.replace("(u, false, false, false)", f"(u, {F5})")
assert "113" not in rest and "226" not in rest, [l for l in rest.splitlines() if "113" in l or "226" in l]
src += "\n" + rest
src += f'''
/-! ## Primes of a cone -/

/-- Rational cones: a prime dividing `T`, `S`, `R` is `2`, `{p}` or `{q}`. -/
theorem cd_genZ {{a b T S R D : ℤ}} (hab : IsCoprime a b) {{k : ℕ}} (hk : D ∣ {N} ^ k)
    (ha : ∃ x y z : ℤ, D * a = x * T + y * S + z * R)
    (hb : ∃ x y z : ℤ, D * b = x * T + y * S + z * R) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ T → (p : ℤ) ∣ S → (p : ℤ) ∣ R → p = 2 ∨ p = {p} ∨ p = {q} := by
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
  have hN : (p : ℤ) ∣ (({N} : ℕ) : ℤ) := by
    have := hpz.dvd_of_dvd_pow (hD.trans hk)
    exact_mod_cast this
  exact cl_prime3 hp (Int.natCast_dvd_natCast.mp hN)

/-- Gaussian cones, `det ∣ {N} ^ k`: a prime dividing `T`, `S`, `R` divides `{N}`. -/
theorem cd_genGk {{M e : ℤ}} (hMe : IsCoprime M e) {{T S R D : GaussianInt}} {{k : ℕ}}
    (hk : D ∣ ({N} : GaussianInt) ^ k)
    (hM : ∃ x y z : GaussianInt, D * M = x * T + y * S + z * R)
    (he : ∃ x y z : GaussianInt, D * e = x * T + y * S + z * R) :
    ∀ p : GaussianInt, Prime p → p ∣ T → p ∣ S → p ∣ R → p ∣ ({N} : GaussianInt) := by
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

end {NS}
'''
d = REPO + f"/CongruentNumberCurves/RankV2/HardPrimes/P{p}"; os.makedirs(d, exist_ok=True)
open(d + "/ClassLemmaQ.lean", "w").write(src)
print(d + "/ClassLemmaQ.lean", len(src.splitlines()), "lines")
