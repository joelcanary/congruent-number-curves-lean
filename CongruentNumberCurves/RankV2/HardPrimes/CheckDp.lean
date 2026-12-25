/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent

/-!
# The class `d = p`: a check modulo `P` with several tangents, for any prime `p = r² + s²`

For `t ∈ {-1, -p}` the check rules out residues of integers `a, b, M, e` modulo `P` (`2 ∣ P`) with
* `(a, b)` and `(M, e)` not both even,
* `t·M² = q1(r, s, a, b)` and `2t·e² = q2(r, s, a, b)`,
* for every tangent `(T, S, R)` of the cone `t·M² = q1(r, s, a, b)` in the list: either `T = R = 0`, or
  `T = κ·u²` and `S = κ'·v²` for an entry `(κ, κ', _, _)` of its table,
* `t₁·(M + e) = q1(r', s', a₁, b₁)` and `t₁·e = q2(r', s', a₁, b₁)` with `(a₁, b₁)` not both even, for an
  entry of the cover.

Nothing here depends on `p`: the data and the `decide +kernel` checks are in the files of each prime.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes

open CongruentNumberCurves.RankV2.SecondDescent

/-- A linear form `v·(M, a, b)`. -/
def lin (v : Int × Int × Int) (M a b : Int) : Int := v.1 * M + v.2.1 * a + v.2.2 * b

/-- A tangent `(T, S, R)` with its table of classes `(κ, κ', mask of κ·□, mask of κ'·□)`. -/
structure Tan where
  T : Int × Int × Int
  S : Int × Int × Int
  R : Int × Int × Int
  KK : List (Int × Int × Nat × Nat)

def gAB (a b : Nat) : Bool := a % 2 == 0 && b % 2 == 0

/-- The residues allowed by one tangent. -/
def tanOk (P : Nat) (g : Tan) (M a b : Int) : Bool :=
  (res P (lin g.T M a b) == 0 && res P (lin g.R M a b) == 0) ||
    g.KK.any fun q => bit q.2.2.1 (res P (lin g.T M a b)) && bit q.2.2.2 (res P (lin g.S M a b))

def coverOk (P : Nat) (LJ : List (Int × Nat)) (M e : Int) : Bool :=
  LJ.any fun q => bit q.2 (res P (q.1 * (M + e)) * P + res P (q.1 * e))

def restC (P : Nat) (r s t : Int) (TL : List Tan) (LJ : List (Int × Nat)) (a b M e : Nat) : Bool :=
  gAB M e || res P (2 * t * e * e - q2 r s a b) != 0 ||
    !(TL.all fun g => tanOk P g M a b) || !(coverOk P LJ M e)

def caseCheck (P : Nat) (r s t : Int) (TL : List Tan) (LJ : List (Int × Nat)) : Bool :=
  allBelow P fun a => allBelow P fun b => gAB a b ||
    allBelow P fun M => res P (t * M * M - q1 r s a b) != 0 ||
      allBelow P fun e => restC P r s t TL LJ a b M e

/-- The masks of a table contain `κ·w²` and `κ'·w²`. -/
def kmOk (P : Nat) (KK : List (Int × Int × Nat × Nat)) : Bool :=
  KK.all fun q => allBelow P fun w =>
    bit q.2.2.1 (res P (q.1 * w * w)) && bit q.2.2.2 (res P (q.2.1 * w * w))

/-- The masks of the cover contain the pairs `(q1, q2)` of the pairs not both even. -/
def ljOk (P : Nat) (LL : List (Int × Int × Int × Nat)) : Bool :=
  LL.all fun q => allBelow P fun x => allBelow P fun y =>
    gAB x y || bit q.2.2.2 (res P (q1 q.2.1 q.2.2.1 x y) * P + res P (q2 q.2.1 q.2.2.1 x y))

/-! ## Soundness -/

section

variable {P : Nat}

theorem q1_modEq {n r s a b a' b' : Int} (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    q1 r s a b ≡ q1 r s a' b' [ZMOD n] := by
  unfold q1
  exact (((ha.mul ha).sub (hb.mul hb)).mul_left r).sub ((ha.mul_left (2 * s)).mul hb)

theorem q2_modEq {n r s a b a' b' : Int} (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    q2 r s a b ≡ q2 r s a' b' [ZMOD n] := by
  unfold q2
  exact (((ha.mul ha).sub (hb.mul hb)).mul_left s).add ((ha.mul_left (2 * r)).mul hb)

theorem lin_modEq {n : Int} (v : Int × Int × Int) {M a b M' a' b' : Int} (hM : M ≡ M' [ZMOD n])
    (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) : lin v M a b ≡ lin v M' a' b' [ZMOD n] := by
  unfold lin
  exact ((hM.mul_left _).add (ha.mul_left _)).add (hb.mul_left _)

theorem gAB_res (hP : 0 < P) (h2 : 2 ∣ P) {a b : Int} (h : ¬((2 : Int) ∣ a ∧ (2 : Int) ∣ b)) :
    gAB (res P a) (res P b) = false := by
  have ea : res P a % 2 = 0 ↔ (2 : Int) ∣ a := by simpa using res_dvd (p := 2) hP h2 a
  have eb : res P b % 2 = 0 ↔ (2 : Int) ∣ b := by simpa using res_dvd (p := 2) hP h2 b
  unfold gAB
  cases h1 : (res P a % 2 == 0) <;> cases h2 : (res P b % 2 == 0) <;>
    simp only [Bool.and_true, Bool.and_false]
  simp only [beq_iff_eq] at h1 h2
  exact absurd ⟨ea.mp h1, eb.mp h2⟩ h

theorem tanOk_res (hP : 0 < P) (g : Tan) (M a b : Int) :
    tanOk P g (res P M) (res P a) (res P b) = tanOk P g M a b := by
  have hM := res_modEq hP M
  have ha := res_modEq hP a
  have hb := res_modEq hP b
  unfold tanOk
  rw [res_eq_of_modEq (lin_modEq g.T hM ha hb), res_eq_of_modEq (lin_modEq g.R hM ha hb),
    res_eq_of_modEq (lin_modEq g.S hM ha hb)]

theorem coverOk_res (hP : 0 < P) (LJ : List (Int × Nat)) (M e : Int) :
    coverOk P LJ (res P M) (res P e) = coverOk P LJ M e := by
  have hM := res_modEq hP M
  have he := res_modEq hP e
  unfold coverOk
  congr 1
  funext q
  rw [res_eq_of_modEq ((hM.add he).mul_left q.1), res_eq_of_modEq (he.mul_left q.1)]

theorem tupleBad_of_caseCheck {r s t : Int} {TL : List Tan} {LJ : List (Int × Nat)}
    (h : caseCheck P r s t TL LJ = true) {a b M e : Nat}
    (ha : a < P) (hb : b < P) (hM : M < P) (he : e < P) :
    (gAB a b || res P (t * M * M - q1 r s a b) != 0 || restC P r s t TL LJ a b M e) = true := by
  have h1 := allBelow_spec (allBelow_spec h a ha) b hb
  beta_reduce at h1
  cases hg : gAB a b
  · rw [hg, Bool.false_or] at h1
    have h2 := allBelow_spec h1 M hM
    beta_reduce at h2
    cases hm : (res P (t * M * M - q1 r s a b) != 0)
    · rw [hm, Bool.false_or] at h2
      have h3 := allBelow_spec h2 e he
      beta_reduce at h3
      simp [h3]
    · simp
  · simp

/-- **The check is sound.** -/
theorem no_tuple (hP : 0 < P) (h2P : 2 ∣ P) {r s t : Int} {TL : List Tan} {LJ : List (Int × Nat)}
    (hc : caseCheck P r s t TL LJ = true) {a b M e : Int}
    (hab : ¬((2 : Int) ∣ a ∧ (2 : Int) ∣ b)) (hMe : ¬((2 : Int) ∣ M ∧ (2 : Int) ∣ e))
    (h1 : t * M * M = q1 r s a b) (h2 : 2 * t * e * e = q2 r s a b)
    (hT : ∀ g ∈ TL, tanOk P g M a b = true) (hL : coverOk P LJ M e = true) : False := by
  have hB := tupleBad_of_caseCheck hc (res_lt hP a) (res_lt hP b) (res_lt hP M) (res_lt hP e)
  have ha := res_modEq hP a
  have hb := res_modEq hP b
  have hM := res_modEq hP M
  have he := res_modEq hP e
  have hgM : (res P (t * ((res P M : Nat) : Int) * ((res P M : Nat) : Int) -
      q1 r s ((res P a : Nat) : Int) ((res P b : Nat) : Int)) != 0) = false := by
    rw [res_eq_of_modEq (((hM.mul_left t).mul hM).sub (q1_modEq ha hb)), h1, sub_self]
    simp [res]
  have hgE : (res P (2 * t * ((res P e : Nat) : Int) * ((res P e : Nat) : Int) -
      q2 r s ((res P a : Nat) : Int) ((res P b : Nat) : Int)) != 0) = false := by
    rw [res_eq_of_modEq (((he.mul_left (2 * t)).mul he).sub (q2_modEq ha hb)), h2, sub_self]
    simp [res]
  have hTT : (TL.all fun g => tanOk P g ((res P M : Nat) : Int) ((res P a : Nat) : Int)
      ((res P b : Nat) : Int)) = true := by
    refine List.all_eq_true.mpr fun g hg => ?_
    rw [tanOk_res hP]
    exact hT g hg
  have hLL : coverOk P LJ ((res P M : Nat) : Int) ((res P e : Nat) : Int) = true := by
    rw [coverOk_res hP]
    exact hL
  unfold restC at hB
  rw [gAB_res hP h2P hab, gAB_res hP h2P hMe, hgM, hgE, hTT, hLL] at hB
  exact absurd hB (by decide)

theorem kk_of_ok (hP : 0 < P) {KK : List (Int × Int × Nat × Nat)} (h : kmOk P KK = true)
    {q : Int × Int × Nat × Nat} (hq : q ∈ KK) {T S u v : Int} (hT : T = q.1 * u * u)
    (hS : S = q.2.1 * v * v) : bit q.2.2.1 (res P T) = true ∧ bit q.2.2.2 (res P S) = true := by
  have h1 := List.all_eq_true.mp h _ hq
  have hu := allBelow_spec h1 (res P u) (res_lt hP u)
  have hv := allBelow_spec h1 (res P v) (res_lt hP v)
  beta_reduce at hu hv
  simp only [Bool.and_eq_true] at hu hv
  have eu := res_modEq hP u
  have ev := res_modEq hP v
  constructor
  · rw [hT, ← res_eq_of_modEq ((eu.mul_left q.1).mul eu)]
    exact hu.1
  · rw [hS, ← res_eq_of_modEq ((ev.mul_left q.2.1).mul ev)]
    exact hv.2

/-- A tangent allows the point: it is degenerate (`T = R = 0`), or `T` and `S` are in the classes of an
entry of its table. -/
theorem tanOk_of (hP : 0 < P) {g : Tan} (hkm : kmOk P g.KK = true) {M a b : Int}
    (h : (lin g.T M a b = 0 ∧ lin g.R M a b = 0) ∨
      ∃ q ∈ g.KK, ∃ u v : Int, lin g.T M a b = q.1 * u * u ∧ lin g.S M a b = q.2.1 * v * v) :
    tanOk P g M a b = true := by
  unfold tanOk
  rcases h with ⟨h1, h2⟩ | ⟨q, hq, u, v, hu, hv⟩
  · rw [h1, h2]
    simp [res]
  · have := kk_of_ok hP hkm hq hu hv
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨q, hq, ?_⟩))
    simp [this.1, this.2]

theorem cover_of_ok (hP : 0 < P) {LL : List (Int × Int × Int × Nat)} (h : ljOk P LL = true)
    {t1 r s : Int} {m : Nat} (hm : (t1, r, s, m) ∈ LL) {X Y a1 b1 : Int}
    (hab : ¬((2 : Int) ∣ a1 ∧ (2 : Int) ∣ b1)) (h2P : 2 ∣ P)
    (h1 : t1 * X = q1 r s a1 b1) (h2 : t1 * Y = q2 r s a1 b1) :
    bit m (res P (t1 * X) * P + res P (t1 * Y)) = true := by
  have hq := allBelow_spec (allBelow_spec (List.all_eq_true.mp h _ hm) (res P a1)
    (res_lt hP a1)) (res P b1) (res_lt hP b1)
  beta_reduce at hq
  rw [gAB_res hP h2P hab, Bool.false_or] at hq
  have ea := res_modEq hP a1
  have eb := res_modEq hP b1
  rw [h1, h2, ← res_eq_of_modEq (q1_modEq ea eb), ← res_eq_of_modEq (q2_modEq ea eb)]
  exact hq

end

end CongruentNumberCurves.RankV2.HardPrimes
