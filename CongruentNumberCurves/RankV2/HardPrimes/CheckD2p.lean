/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.HardPrimes.CheckDp
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The class `d = 2p`: a check modulo `64` with several tangents, for any prime `p`

`reduce` with `(r, s)` and `m = 1` gives `t·M² = q1(r, s, a, b)` and `t·e² = q2(r, s, a, b)`. A tangent is
rational (`T`, `S`, `R` linear in `M, e, a, b`, classes `(κ, ρ)` in `ℤ`) or Gaussian (`T`, `S`, `R` linear
over `ℤ[i]`, classes in `ℤ[i]`, read through `re·64 + im`). It allows a residue if it is degenerate
(`T = R = 0`) or if `T` and `S` are in the classes of an entry of its table. Nothing here depends on `p`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes

open CongruentNumberCurves.RankV2.SecondDescent

/-- `cM·M + ce·e + ca·a + cb·b`. -/
structure RForm where
  (cM ce ca cb : Int)

/-- `(mr + i·mi)·M + (er + i·ei)·e + (lr + i·li)·(a + i·b)`. -/
structure GForm where
  (mr mi er ei lr li : Int)

def RForm.ev (F : RForm) (M e a b : Int) : Int := F.cM * M + F.ce * e + F.ca * a + F.cb * b

def GForm.re (F : GForm) (M e a b : Int) : Int := F.mr * M + F.er * e + F.lr * a - F.li * b

def GForm.im (F : GForm) (M e a b : Int) : Int := F.mi * M + F.ei * e + F.li * a + F.lr * b

def gidx (F : GForm) (M e a b : Int) : Nat := res 64 (F.re M e a b) * 64 + res 64 (F.im M e a b)

/-- A rational tangent with its table `(κ, ρ, mask of κ·□, mask of ρ·□)`. -/
structure RTan where
  T : RForm
  S : RForm
  R : RForm
  KK : List (Int × Int × Nat × Nat)

/-- A Gaussian tangent with its table `(κ, ρ, mask of κ·□, mask of ρ·□)` (indices `re·64 + im`). -/
structure GTan where
  T : GForm
  S : GForm
  R : GForm
  KK : List ((Int × Int) × (Int × Int) × Nat × Nat)

def rtanOk (g : RTan) (M e a b : Int) : Bool :=
  (res 64 (g.T.ev M e a b) == 0 && res 64 (g.R.ev M e a b) == 0) ||
    g.KK.any fun q => bit q.2.2.1 (res 64 (g.T.ev M e a b)) && bit q.2.2.2 (res 64 (g.S.ev M e a b))

def gtanOk (g : GTan) (M e a b : Int) : Bool :=
  (gidx g.T M e a b == 0 && gidx g.R M e a b == 0) ||
    g.KK.any fun q => bit q.2.2.1 (gidx g.T M e a b) && bit q.2.2.2 (gidx g.S M e a b)

/-! ## The check modulo 64 -/

def gM2 (r s t : Int) (a b M : Nat) : Bool := res 64 (t * M * M) != res 64 (q1 r s a b)

def rest2 (r s t : Int) (RL : List RTan) (GL : List GTan) (a b M e : Nat) : Bool :=
  gAB M e || res 64 (t * e * e) != res 64 (q2 r s a b) ||
    !(RL.all fun g => rtanOk g M e a b) || !(GL.all fun g => gtanOk g M e a b)

/-- The check for one residue `a`; split off so that the kernel checks it one `a` at a time. -/
def checkA2 (r s t : Int) (RL : List RTan) (GL : List GTan) (a : Nat) : Bool :=
  allBelow 64 fun b => gAB a b ||
    allBelow 64 fun M => gM2 r s t a b M ||
      allBelow 64 fun e => rest2 r s t RL GL a b M e

def check2 (r s t : Int) (RL : List RTan) (GL : List GTan) : Bool :=
  allBelow 64 (checkA2 r s t RL GL)

theorem allBelow_succ {k : Nat} {f : Nat → Bool} (h : f k = true) (h' : allBelow k f = true) :
    allBelow (k + 1) f = true := by
  simp only [allBelow, h, h', Bool.and_self]

/-- The masks contain `κ·w²` and `ρ·w²` modulo 64. -/
def kmOk2 (KK : List (Int × Int × Nat × Nat)) : Bool := kmOk 64 KK

/-- The residues of the squares `(x + i·y)²` modulo 64, as the bits `re·64 + im` (344 of them). -/
def SQ64 : Nat :=
  4095642672208441202490730494153851341706825763010004851708768562317938401977400317197771697325168970032511057161862443926990335666104289855855024594410676728289474329320948779435264986162230336897045461702109850518807596660099702686467981132435778972846971155653375506657227395505141917708210020737178455527400748320440223988871028367940816843109234792998263150873131373916013799858660397849445164145391307042121181364540881994173852550308816820623887215533163486485423675496268292037847473178769530176237573045426898485773172323491946303108244778007063346018436487666042040834013175084226097090374546571111994251761230937028572511648808080153927031529352116408966208579007171720702659001076342203975411877115027714948870024280030773865610189329969699900246191237552967889006091192443104299897730761542496017535152240902058182183915001930054262062014440723018812575709028400313669605273985912935660045329875850262839877775253453921609622704480639183198080065202789892526441907528232624366536038803242325241732655480732776001359459812007192376581293738917933720872826000384302389008731693032806154172660891416681986825028093974387199076237262397046258324224436889232098674072629307328782890976674955254180994895889879540066850980101

def sqOk : Bool :=
  allBelow 64 fun x => allBelow 64 fun y =>
    bit SQ64 (res 64 ((x : Int) * x - (y : Int) * y) * 64 + res 64 (2 * (x : Int) * y))

theorem sqOk_true : sqOk = true := by decide +kernel

/-- The index of `k·(A + i·B)` modulo 64. -/
def mulidx (k : Int × Int) (A B : Int) : Nat :=
  res 64 (k.1 * A - k.2 * B) * 64 + res 64 (k.1 * B + k.2 * A)

/-- The Gaussian masks contain `κ·s` and `ρ·s` for each of the 344 squares `s` modulo 64. -/
def kgOk (KK : List ((Int × Int) × (Int × Int) × Nat × Nat)) : Bool :=
  allBelow 4096 fun i => !bit SQ64 i ||
    KK.all fun q => bit q.2.2.1 (mulidx q.1 (i / 64 : Nat) (i % 64 : Nat)) &&
      bit q.2.2.2 (mulidx q.2.1 (i / 64 : Nat) (i % 64 : Nat))

/-! ## Soundness -/

theorem h64 : (0 : Nat) < 64 := by norm_num

theorem ev_modEq (F : RForm) {n M e a b M' e' a' b' : Int} (hM : M ≡ M' [ZMOD n])
    (he : e ≡ e' [ZMOD n]) (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    F.ev M e a b ≡ F.ev M' e' a' b' [ZMOD n] := by
  unfold RForm.ev
  exact (((hM.mul_left _).add (he.mul_left _)).add (ha.mul_left _)).add (hb.mul_left _)

theorem re_modEq (F : GForm) {n M e a b M' e' a' b' : Int} (hM : M ≡ M' [ZMOD n])
    (he : e ≡ e' [ZMOD n]) (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    F.re M e a b ≡ F.re M' e' a' b' [ZMOD n] := by
  unfold GForm.re
  exact (((hM.mul_left _).add (he.mul_left _)).add (ha.mul_left _)).sub (hb.mul_left _)

theorem im_modEq (F : GForm) {n M e a b M' e' a' b' : Int} (hM : M ≡ M' [ZMOD n])
    (he : e ≡ e' [ZMOD n]) (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    F.im M e a b ≡ F.im M' e' a' b' [ZMOD n] := by
  unfold GForm.im
  exact (((hM.mul_left _).add (he.mul_left _)).add (ha.mul_left _)).add (hb.mul_left _)

theorem gidx_res (F : GForm) (M e a b : Int) :
    gidx F (res 64 M) (res 64 e) (res 64 a) (res 64 b) = gidx F M e a b := by
  have hM := res_modEq h64 M
  have he := res_modEq h64 e
  have ha := res_modEq h64 a
  have hb := res_modEq h64 b
  unfold gidx
  rw [res_eq_of_modEq (re_modEq F hM he ha hb), res_eq_of_modEq (im_modEq F hM he ha hb)]

theorem rtanOk_res (g : RTan) (M e a b : Int) :
    rtanOk g (res 64 M) (res 64 e) (res 64 a) (res 64 b) = rtanOk g M e a b := by
  have hM := res_modEq h64 M
  have he := res_modEq h64 e
  have ha := res_modEq h64 a
  have hb := res_modEq h64 b
  unfold rtanOk
  rw [res_eq_of_modEq (ev_modEq g.T hM he ha hb), res_eq_of_modEq (ev_modEq g.R hM he ha hb),
    res_eq_of_modEq (ev_modEq g.S hM he ha hb)]

theorem gtanOk_res (g : GTan) (M e a b : Int) :
    gtanOk g (res 64 M) (res 64 e) (res 64 a) (res 64 b) = gtanOk g M e a b := by
  unfold gtanOk
  rw [gidx_res, gidx_res, gidx_res]

theorem tupleBad2 {r s t : Int} {RL : List RTan} {GL : List GTan}
    (h : check2 r s t RL GL = true) {a b M e : Nat}
    (ha : a < 64) (hb : b < 64) (hM : M < 64) (he : e < 64) :
    (gAB a b || gM2 r s t a b M || rest2 r s t RL GL a b M e) = true := by
  have h1 := allBelow_spec (allBelow_spec h a ha) b hb
  beta_reduce at h1
  cases hg : gAB a b
  · rw [hg, Bool.false_or] at h1
    have h2 := allBelow_spec h1 M hM
    beta_reduce at h2
    cases hm : gM2 r s t a b M
    · rw [hm, Bool.false_or] at h2
      have h3 := allBelow_spec h2 e he
      beta_reduce at h3
      simp [h3]
    · simp
  · simp

/-- **The check is sound.** -/
theorem no_tuple2 {r s t : Int} {RL : List RTan} {GL : List GTan} (hc : check2 r s t RL GL = true)
    {a b M e : Int} (hab : ¬((2 : Int) ∣ a ∧ (2 : Int) ∣ b)) (hMe : ¬((2 : Int) ∣ M ∧ (2 : Int) ∣ e))
    (h1 : t * M * M = q1 r s a b) (h2 : t * e * e = q2 r s a b)
    (hR : ∀ g ∈ RL, rtanOk g M e a b = true) (hG : ∀ g ∈ GL, gtanOk g M e a b = true) : False := by
  have hT := tupleBad2 hc (res_lt h64 a) (res_lt h64 b) (res_lt h64 M) (res_lt h64 e)
  have ha := res_modEq h64 a
  have hb := res_modEq h64 b
  have hM := res_modEq h64 M
  have he := res_modEq h64 e
  have hgM : gM2 r s t (res 64 a) (res 64 b) (res 64 M) = false := by
    unfold gM2
    rw [res_eq_of_modEq ((hM.mul_left t).mul hM), res_eq_of_modEq (q1_modEq ha hb), h1]
    exact bne_self_eq_false _
  have hgE : (res 64 (t * ((res 64 e : Nat) : Int) * ((res 64 e : Nat) : Int)) !=
      res 64 (q2 r s ((res 64 a : Nat) : Int) ((res 64 b : Nat) : Int))) = false := by
    rw [res_eq_of_modEq ((he.mul_left t).mul he), res_eq_of_modEq (q2_modEq ha hb), h2]
    exact bne_self_eq_false _
  have hRR : (RL.all fun g => rtanOk g ((res 64 M : Nat) : Int) ((res 64 e : Nat) : Int)
      ((res 64 a : Nat) : Int) ((res 64 b : Nat) : Int)) = true :=
    List.all_eq_true.mpr fun g hg => by rw [rtanOk_res]; exact hR g hg
  have hGG : (GL.all fun g => gtanOk g ((res 64 M : Nat) : Int) ((res 64 e : Nat) : Int)
      ((res 64 a : Nat) : Int) ((res 64 b : Nat) : Int)) = true :=
    List.all_eq_true.mpr fun g hg => by rw [gtanOk_res]; exact hG g hg
  unfold rest2 at hT
  rw [gAB_res h64 (by norm_num) hab, gAB_res h64 (by norm_num) hMe, hgM, hgE, hRR, hGG] at hT
  exact absurd hT (by decide)

theorem sq_mem (x y : Int) :
    bit SQ64 (res 64 (x * x - y * y) * 64 + res 64 (2 * x * y)) = true := by
  have h := allBelow_spec (allBelow_spec sqOk_true (res 64 x) (res_lt h64 x)) (res 64 y)
    (res_lt h64 y)
  beta_reduce at h
  have hx := res_modEq h64 x
  have hy := res_modEq h64 y
  rwa [res_eq_of_modEq ((hx.mul hx).sub (hy.mul hy)), res_eq_of_modEq ((hx.mul_left 2).mul hy)] at h

theorem mulidx_modEq (k : Int × Int) {A B A' B' : Int} (hA : A ≡ A' [ZMOD 64])
    (hB : B ≡ B' [ZMOD 64]) : mulidx k A B = mulidx k A' B' := by
  unfold mulidx
  rw [res_eq_of_modEq ((hA.mul_left k.1).sub (hB.mul_left k.2)),
    res_eq_of_modEq ((hB.mul_left k.1).add (hA.mul_left k.2))]

theorem kg_at {KK : List ((Int × Int) × (Int × Int) × Nat × Nat)} (h : kgOk KK = true)
    {q : (Int × Int) × (Int × Int) × Nat × Nat} (hm : q ∈ KK) (x y : Int) :
    bit q.2.2.1 (mulidx q.1 (x * x - y * y) (2 * x * y)) = true ∧
      bit q.2.2.2 (mulidx q.2.1 (x * x - y * y) (2 * x * y)) = true := by
  have r1 := res_lt h64 (x * x - y * y)
  have r2 := res_lt h64 (2 * x * y)
  have h1 := allBelow_spec h (res 64 (x * x - y * y) * 64 + res 64 (2 * x * y)) (by omega)
  beta_reduce at h1
  simp only [sq_mem x y, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 _ hm
  simp only [Bool.and_eq_true] at h2
  have hd : (res 64 (x * x - y * y) * 64 + res 64 (2 * x * y)) / 64 = res 64 (x * x - y * y) := by
    omega
  have hmd : (res 64 (x * x - y * y) * 64 + res 64 (2 * x * y)) % 64 = res 64 (2 * x * y) := by
    omega
  rw [hd, hmd, mulidx_modEq q.1 (res_modEq h64 _) (res_modEq h64 _),
    mulidx_modEq q.2.1 (res_modEq h64 _) (res_modEq h64 _)] at h2
  exact h2

/-- A rational tangent allows the point. -/
theorem rtanOk_of {g : RTan} (hkm : kmOk 64 g.KK = true) {M e a b : Int}
    (h : (g.T.ev M e a b = 0 ∧ g.R.ev M e a b = 0) ∨
      ∃ q ∈ g.KK, ∃ u v : Int, g.T.ev M e a b = q.1 * u * u ∧ g.S.ev M e a b = q.2.1 * v * v) :
    rtanOk g M e a b = true := by
  unfold rtanOk
  rcases h with ⟨h1, h2⟩ | ⟨q, hq, u, v, hu, hv⟩
  · rw [h1, h2]
    simp [res]
  · have := kk_of_ok h64 hkm hq hu hv
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨q, hq, ?_⟩))
    simp [this.1, this.2]

/-- A Gaussian tangent allows the point. -/
theorem gtanOk_of {g : GTan} (hkg : kgOk g.KK = true) {M e a b : Int}
    (h : (g.T.re M e a b = 0 ∧ g.T.im M e a b = 0 ∧ g.R.re M e a b = 0 ∧ g.R.im M e a b = 0) ∨
      ∃ q ∈ g.KK, ∃ x y z w : Int,
        g.T.re M e a b = q.1.1 * (x * x - y * y) - q.1.2 * (2 * x * y) ∧
        g.T.im M e a b = q.1.1 * (2 * x * y) + q.1.2 * (x * x - y * y) ∧
        g.S.re M e a b = q.2.1.1 * (z * z - w * w) - q.2.1.2 * (2 * z * w) ∧
        g.S.im M e a b = q.2.1.1 * (2 * z * w) + q.2.1.2 * (z * z - w * w)) :
    gtanOk g M e a b = true := by
  unfold gtanOk
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨q, hq, x, y, z, w, hTr, hTi, hSr, hSi⟩
  · unfold gidx
    rw [h1, h2, h3, h4]
    simp [res]
  · have k1 := (kg_at hkg hq x y).1
    have k2 := (kg_at hkg hq z w).2
    unfold mulidx at k1 k2
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨q, hq, ?_⟩))
    unfold gidx
    rw [hTr, hTi, hSr, hSi]
    simp [k1, k2]

/-- The real and imaginary parts of `k·γ²`. -/
theorem g_sq {T k γ : GaussianInt} (h : T = k * γ * γ) :
    T.re = k.re * (γ.re * γ.re - γ.im * γ.im) - k.im * (2 * γ.re * γ.im) ∧
      T.im = k.re * (2 * γ.re * γ.im) + k.im * (γ.re * γ.re - γ.im * γ.im) := by
  subst h
  constructor <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

theorem g_ne {x y : ℤ} (h : ¬(x = 0 ∧ y = 0)) : (⟨x, y⟩ : GaussianInt) ≠ 0 := by
  intro h0
  exact h ⟨by simpa using congrArg Zsqrtd.re h0, by simpa using congrArg Zsqrtd.im h0⟩

end CongruentNumberCurves.RankV2.HardPrimes
