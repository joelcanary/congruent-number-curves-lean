/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.HardPrimes.CheckDp
public import CongruentNumberCurves.RankV2.HardPrimes.CheckD2p
public import Mathlib.Tactic.IntervalCases

/-!
# The class `d = 2`: a `p`-adic check with masks of size `p`, for any prime `p`

A residue `x` modulo `p²` gets a *code*: `4` if `p² ∣ x`, `2 + [x/p is a square mod p]` if `p ∥ x`, and
`[x is a square mod p]` otherwise. The squares modulo `p` are a mask `qrm` of `p` bits, checked by the kernel to be
multiplicative (`qrMulOk`) and to contain every nonzero square (`qrSqOk`). Then `code (β·x)` is `code x`, flipped
when `β` is not a square (`code_mul`), and `code (X²·x)` is `4` or `code x` (`code_sq`).

For a point of the cones, scaled by a unit `β` so that `b = 1` (or `a = 1`), the six codes of `T_A`, `S_A`, `σ±(T_G)`,
`σ±(S_G)` (`σ±(i) = ±j`, `j² ≡ -1 mod p²`) are compared with the patterns `EM` that the square classes allow. The
check `chkBase` does not run over all residues modulo `p²`. For each of the `p + 1` bases `(i, 1)`, `(1, 0)` modulo `p`
and each lift of `a` (or `b`) modulo `p²`, the two cone equations fix the free variable `F` modulo `p` up to sign
(`candF`, from a table of square roots) and the Hensel variable `H` modulo `p²` up to sign (`candH`, one Hensel step
with a table of inverses); the tables are checked by the kernel (`sqTabOk`, `invOk`). For each candidate the row is
compared once with the coordinates that move with `F` widened to a wildcard, and only if that fails for all `p`
lifts of `F` (`rowsOK`). Nothing here depends on `p`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes

open CongruentNumberCurves.RankV2.SecondDescent

/-! ## Codes modulo `p²` -/

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]

def code (p qrm : Nat) (x : Int) : Nat :=
  if res (p * p) x = 0 then 4
  else if res p x = 0 then (if bit qrm (res p (x / p)) then 3 else 2)
  else (if bit qrm (res p x) then 1 else 0)

def flipc (c : Nat) : Nat := if c = 4 then 4 else if c % 2 = 0 then c + 1 else c - 1

def flipIf (f : Bool) (c : Nat) : Nat := if f then c else flipc c

def qrMulOk (p qrm : Nat) : Bool :=
  allBelow p fun x => x == 0 || allBelow p fun y => y == 0 ||
    (bit qrm (x * y % p) == (bit qrm x == bit qrm y))

def qrSqOk (p qrm : Nat) : Bool := allBelow p fun w => w == 0 || bit qrm (w * w % p)

theorem res_zero {P : Nat} (hP : 0 < P) {x : Int} : res P x = 0 ↔ (P : Int) ∣ x := by
  have h := res_dvd (p := P) hP (dvd_refl P) x
  rwa [Nat.mod_eq_of_lt (res_lt hP x)] at h

theorem res_natCast {P : Nat} (n : Nat) : res P (n : Int) = n % P := by
  unfold res
  rw [← Int.natCast_mod]
  rfl

theorem res_mul_eq {P : Nat} (hP : 0 < P) (x y : Int) : res P (x * y) = res P x * res P y % P := by
  rw [← res_natCast]
  apply res_eq_of_modEq
  push_cast
  exact ((res_modEq hP x).mul (res_modEq hP y)).symm

theorem res_ne_of {p : Nat} (hp : 0 < p) {x : Int} (h : ¬(p : Int) ∣ x) : res p x ≠ 0 :=
  fun h0 => h ((res_zero hp).mp h0)

theorem qr_mul {p qrm : Nat} (hp : 0 < p) (hm : qrMulOk p qrm = true) {x y : Int}
    (hx : ¬(p : Int) ∣ x) (hy : ¬(p : Int) ∣ y) :
    bit qrm (res p (x * y)) = (bit qrm (res p x) == bit qrm (res p y)) := by
  have h1 := allBelow_spec hm (res p x) (res_lt hp x)
  beta_reduce at h1
  rw [show (res p x == 0) = false from by simp [res_ne_of hp hx], Bool.false_or] at h1
  have h2 := allBelow_spec h1 (res p y) (res_lt hp y)
  beta_reduce at h2
  rw [show (res p y == 0) = false from by simp [res_ne_of hp hy], Bool.false_or] at h2
  rw [res_mul_eq hp]
  exact beq_iff_eq.mp h2

theorem qr_sq {p qrm : Nat} (hp : 0 < p) (hs : qrSqOk p qrm = true) {x : Int} (hx : ¬(p : Int) ∣ x) :
    bit qrm (res p (x * x)) = true := by
  have h1 := allBelow_spec hs (res p x) (res_lt hp x)
  beta_reduce at h1
  rw [show (res p x == 0) = false from by simp [res_ne_of hp hx], Bool.false_or] at h1
  rw [res_mul_eq hp]
  exact h1

theorem code_mul {p qrm : Nat} (hp : p.Prime) (hm : qrMulOk p qrm = true) {β x : Int}
    (hβ : ¬(p : Int) ∣ β) :
    code p qrm (β * x) = flipIf (bit qrm (res p β)) (code p qrm x) := by
  have hp0 : 0 < p := hp.pos
  have hpp : 0 < p * p := Nat.mul_pos hp0 hp0
  have hpz : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
  have hp' : (p : Int) ≠ 0 := by exact_mod_cast hp0.ne'
  have hcop : IsCoprime (p : Int) β := (Prime.coprime_iff_not_dvd hpz).mpr hβ
  have hcop2 : IsCoprime ((p * p : Nat) : Int) β := by push_cast; exact hcop.mul_left hcop
  have e2 : ((p * p : Nat) : Int) ∣ β * x ↔ ((p * p : Nat) : Int) ∣ x :=
    ⟨fun h => hcop2.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h β⟩
  have e1 : (p : Int) ∣ β * x ↔ (p : Int) ∣ x :=
    ⟨fun h => (hpz.dvd_or_dvd h).resolve_left hβ, fun h => dvd_mul_of_dvd_right h β⟩
  unfold code
  by_cases h2 : ((p * p : Nat) : Int) ∣ x
  · rw [ite_t ((res_zero hpp).mpr (e2.mpr h2)), ite_t ((res_zero hpp).mpr h2)]
    cases bit qrm (res p β) <;> simp [flipIf, flipc]
  · rw [ite_f (fun h => h2 (e2.mp ((res_zero hpp).mp h))), ite_f (fun h => h2 ((res_zero hpp).mp h))]
    by_cases h1 : (p : Int) ∣ x
    · obtain ⟨y, rfl⟩ := h1
      have hy : ¬(p : Int) ∣ y := fun ⟨z, hz⟩ => h2 ⟨z, by push_cast; rw [hz]; ring⟩
      rw [ite_t ((res_zero hp0).mpr (e1.mpr ⟨y, rfl⟩)), ite_t ((res_zero hp0).mpr ⟨y, rfl⟩)]
      rw [show β * (↑p * y) = ↑p * (β * y) by ring, Int.mul_ediv_cancel_left _ hp',
        Int.mul_ediv_cancel_left _ hp', qr_mul hp0 hm hβ hy]
      cases bit qrm (res p β) <;> cases bit qrm (res p y) <;> simp [flipIf, flipc]
    · rw [ite_f (fun h => h1 (e1.mp ((res_zero hp0).mp h))), ite_f (fun h => h1 ((res_zero hp0).mp h)),
        qr_mul hp0 hm hβ h1]
      cases bit qrm (res p β) <;> cases bit qrm (res p x) <;> simp [flipIf, flipc]

theorem code_sq {p qrm : Nat} (hp : p.Prime) (hm : qrMulOk p qrm = true) (hs : qrSqOk p qrm = true)
    (X x : Int) : code p qrm (X * X * x) = 4 ∨ code p qrm (X * X * x) = code p qrm x := by
  by_cases hX : (p : Int) ∣ X
  · left
    obtain ⟨y, rfl⟩ := hX
    unfold code
    rw [ite_t ((res_zero (Nat.mul_pos hp.pos hp.pos)).mpr ⟨y * y * x, by push_cast; ring⟩)]
  · right
    have hpz := Nat.prime_iff_prime_int.mp hp
    have hXX : ¬(p : Int) ∣ X * X := fun h => hX ((hpz.dvd_or_dvd h).elim id id)
    rw [code_mul hp hm hXX, qr_sq hp.pos hs hX]
    rfl

theorem code_congr {p qrm : Nat} (hp : 0 < p) {x y : Int} (h : x ≡ y [ZMOD ((p * p : Nat) : Int)]) :
    code p qrm x = code p qrm y := by
  have hp' : (p : Int) ≠ 0 := by exact_mod_cast hp.ne'
  have h' : x ≡ y [ZMOD (p : Int) * p] := by push_cast at h; exact h
  have h1 : x ≡ y [ZMOD (p : Int)] := Int.ModEq.of_mul_right (p : Int) h'
  have key : (p : Int) ∣ y → res p (x / ↑p) = res p (y / ↑p) := by
    intro hy
    have hx : (p : Int) ∣ x := by
      have := dvd_sub hy (Int.ModEq.dvd h1)
      simpa using this
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨k', rfl⟩ := hy
    rw [Int.mul_ediv_cancel_left _ hp', Int.mul_ediv_cancel_left _ hp']
    exact res_eq_of_modEq (Int.ModEq.mul_left_cancel' hp' h')
  unfold code
  rw [res_eq_of_modEq h, res_eq_of_modEq h1]
  by_cases hy : (p : Int) ∣ y
  · rw [key hy]
  · simp [res_ne_of hp hy]

/-! ## Patterns -/

def hits (EM : Nat) : List Nat → Nat → Bool
  | [], acc => bit EM acc
  | c :: cs, acc => if c = 4 then (hits EM cs (acc * 4) || hits EM cs (acc * 4 + 1) ||
      hits EM cs (acc * 4 + 2) || hits EM cs (acc * 4 + 3)) else hits EM cs (acc * 4 + c)

def idx : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => idx cs (acc * 4 + c)

theorem hits_of {EM : Nat} {row e : List Nat}
    (hf : List.Forall₂ (fun r c => c < 4 ∧ (r = 4 ∨ r = c)) row e) :
    ∀ acc, bit EM (idx e acc) = true → hits EM row acc = true := by
  induction hf with
  | nil => intro acc h; exact h
  | @cons r c rs cs hrc _ ih =>
    intro acc h
    obtain ⟨hc, hrc⟩ := hrc
    have h' := ih (acc * 4 + c) h
    unfold hits
    rcases hrc with rfl | rfl
    · rw [ite_t rfl]
      interval_cases c <;> simp_all
    · rw [ite_f (by omega)]
      exact h'

/-! ## The case data and the check -/

/-- A case of `d = 2`: `t1·M² = q1(1, 1, a, b)`, `t2·e² = q2(1, 1, a, b)`; the rational tangent `(T_A, S_A)` in
`(M, a, b)`, the Gaussian tangent `(T_G, S_G)`, and the patterns `EM` the classes allow. `sw`: `p ∣ t2` (else
`p ∣ t1`). -/
structure D2C where
  t1 : Int
  t2 : Int
  sw : Bool
  TA : Int × Int × Int
  SA : Int × Int × Int
  TG : GForm
  SG : GForm
  EM : Nat

/-- `σ(F) = F.re + s·j·F.im`. -/
def sgm (j : Int) (F : GForm) (M e a b s : Int) : Int := F.re M e a b + s * j * F.im M e a b

def rowc (p qrm : Nat) (j : Int) (C : D2C) (M e a b : Int) : List Nat :=
  [code p qrm (lin C.TA M a b), code p qrm (lin C.SA M a b), code p qrm (sgm j C.TG M e a b 1),
    code p qrm (sgm j C.TG M e a b (-1)), code p qrm (sgm j C.SG M e a b 1),
    code p qrm (sgm j C.SG M e a b (-1))]

def nz (P : Nat) (x : Int) : Bool := res P x != 0

def baseA (p i : Nat) : Int := if i < p then (i : Int) else 1
def baseB (p i : Nat) : Int := if i < p then 1 else 0
def liftA (p i u : Nat) : Int := if i < p then (i : Int) + p * u else 1
def liftB (p i u : Nat) : Int := if i < p then 1 else p * u

/-! ### Tables modulo `p` -/

/-- Entry `x` of a table packed in fields of `W` bits. -/
def tget (T W x : Nat) : Nat := (T >>> (W * x)) % 2 ^ W

/-- `sqT` holds a nonzero square root of every nonzero square modulo `p`. -/
def sqTabOk (p qrm sqT W : Nat) : Bool :=
  allBelow p fun x => !bit qrm x ||
    (decide (tget sqT W x < p) && tget sqT W x != 0 && tget sqT W x * tget sqT W x % p == x)

/-- `invT` holds the inverse of every nonzero residue modulo `p`. -/
def invOk (p invT W : Nat) : Bool :=
  allBelow p fun x => x == 0 || (decide (tget invT W x < p) && x * tget invT W x % p == 1)

/-! ### The check -/

/-- `(q_H, q_F)`: the forms of the Hensel variable `H` (coefficient `-1`) and of the free variable `F`
(coefficient `-p`). -/
def qHF (sw : Bool) (a b : Int) : Int × Int :=
  if sw then (q1 1 1 a b, q2 1 1 a b) else (q2 1 1 a b, q1 1 1 a b)

/-- The row with `H` and `F` in their places (`sw`: `H = M`, `F = e`; else `H = e`, `F = M`). -/
def rowAt (p qrm : Nat) (j : Int) (C : D2C) (H F a b : Int) : List Nat :=
  if C.sw then rowc p qrm j C H F a b else rowc p qrm j C F H a b

/-- The coefficient of the free variable in each coordinate of the row. -/
def kF (j : Int) (C : D2C) : List Int :=
  if C.sw then [0, 0, C.TG.er + 1 * j * C.TG.ei, C.TG.er + -1 * j * C.TG.ei, C.SG.er + 1 * j * C.SG.ei,
    C.SG.er + -1 * j * C.SG.ei]
  else [C.TA.1, C.SA.1, C.TG.mr + 1 * j * C.TG.mi, C.TG.mr + -1 * j * C.TG.mi, C.SG.mr + 1 * j * C.SG.mi,
    C.SG.mr + -1 * j * C.SG.mi]

/-- A coordinate keeps its code when it is a unit or does not move with `F`; otherwise it becomes the wildcard. -/
def widen (p : Nat) : List Nat → List Int → List Nat
  | c :: cs, k :: ks => (if decide (c < 2) || res p k == 0 then c else 4) :: widen p cs ks
  | _, _ => []

/-- The rows of one candidate `(H, F mod p)` as `F` runs over its lifts: one widened comparison, else all `p`. -/
def rowsOK (p qrm : Nat) (j : Int) (C : D2C) (H F a b : Int) : Bool :=
  !hits C.EM (widen p (rowAt p qrm j C H F a b) (kF j C)) 0 ||
    allBelow p fun wf => !hits C.EM (rowAt p qrm j C H (F + p * wf) a b) 0

/-- The candidates for `F mod p` with `F² ≡ x`. -/
def candF (p qrm sqT W x : Nat) : List Nat :=
  if x = 0 then [0] else if bit qrm x then [tget sqT W x, p - tget sqT W x] else []

/-- The Hensel step: the `w` with `(r + p·w)² ≡ y (mod p²)`. -/
def hstep (p invT W y r : Nat) : Nat := (y + p * p - r * r) / p % p * tget invT W (2 * r % p) % p

/-- The candidates for `H mod p²` with `H² ≡ y`. -/
def candH (p qrm sqT invT W y : Nat) : List Nat :=
  if y % p = 0 then (if y = 0 then (List.range p).map (p * ·) else [])
  else if bit qrm (y % p) then
    [tget sqT W (y % p) + p * hstep p invT W y (tget sqT W (y % p)),
      p * p - (tget sqT W (y % p) + p * hstep p invT W y (tget sqT W (y % p)))]
  else []

/-- The check of the lift `(a, b) = (liftA, liftB)` of the base `i`. -/
def chkLift (p qrm : Nat) (j : Int) (sqT invT W : Nat) (C : D2C) (i u : Nat) : Bool :=
  (candH p qrm sqT invT W (res (p * p) (-(qHF C.sw (liftA p i u) (liftB p i u)).1))).all fun h =>
    (candF p qrm sqT W (res p (-((qHF C.sw (liftA p i u) (liftB p i u)).2 / p)))).all fun f =>
      (h % p == 0 && f == 0) || rowsOK p qrm j C h f (liftA p i u) (liftB p i u)

/-- The check of the base `i` (`(i, 1)` for `i < p`, `(1, 0)` for `i = p`): `p ∤ q_F`, or every lift passes. -/
def chkBase (p qrm : Nat) (j : Int) (sqT invT W : Nat) (C : D2C) (i : Nat) : Bool :=
  nz p (qHF C.sw (baseA p i) (baseB p i)).2 || allBelow p (chkLift p qrm j sqT invT W C i)


/-! ## Soundness of the check -/

theorem nz_false {P : Nat} (hP : 0 < P) {x : Int} (h : (P : Int) ∣ x) : nz P x = false := by
  simp [nz, (res_zero hP).mpr h]

theorem or_l {a b : Bool} (h : (a || b) = true) (ha : a = false) : b = true := by
  rw [ha, Bool.false_or] at h; exact h

theorem q1_scale (β a b : Int) : q1 1 1 (β * a) (β * b) = β * β * q1 1 1 a b := by unfold q1; ring

theorem q2_scale (β a b : Int) : q2 1 1 (β * a) (β * b) = β * β * q2 1 1 a b := by unfold q2; ring

theorem lin_scale (v : Int × Int × Int) (β M a b : Int) : lin v (β * M) (β * a) (β * b) = β * lin v M a b := by
  unfold lin; ring

theorem sgm_modEq (j : Int) (F : GForm) (s : Int) {n M e a b M' e' a' b' : Int} (hM : M ≡ M' [ZMOD n])
    (he : e ≡ e' [ZMOD n]) (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    sgm j F M e a b s ≡ sgm j F M' e' a' b' s [ZMOD n] := by
  unfold sgm
  exact (re_modEq F hM he ha hb).add ((im_modEq F hM he ha hb).mul_left _)

theorem rowc_congr {p qrm : Nat} {j : Int} {C : D2C} (hp : 0 < p) {M e a b M' e' a' b' : Int}
    (hM : M ≡ M' [ZMOD ((p * p : Nat) : Int)]) (he : e ≡ e' [ZMOD ((p * p : Nat) : Int)])
    (ha : a ≡ a' [ZMOD ((p * p : Nat) : Int)]) (hb : b ≡ b' [ZMOD ((p * p : Nat) : Int)]) :
    rowc p qrm j C M e a b = rowc p qrm j C M' e' a' b' := by
  unfold rowc
  rw [code_congr hp (lin_modEq C.TA hM ha hb), code_congr hp (lin_modEq C.SA hM ha hb),
    code_congr hp (sgm_modEq j C.TG 1 hM he ha hb), code_congr hp (sgm_modEq j C.TG (-1) hM he ha hb),
    code_congr hp (sgm_modEq j C.SG 1 hM he ha hb), code_congr hp (sgm_modEq j C.SG (-1) hM he ha hb)]

theorem modEq_down {p : Nat} {x y : Int} (h : x ≡ y [ZMOD ((p * p : Nat) : Int)]) : x ≡ y [ZMOD p] :=
  Int.ModEq.of_mul_right (p : Int) (by push_cast at h; exact h)

theorem natCast_split {p : Nat} (x : Nat) : ((x % p : Nat) : Int) + p * ((x / p : Nat) : Int) = (x : Int) := by
  exact_mod_cast Nat.mod_add_div x p

/-- A unit `β` and a base `i`, lift `u` with `(liftA, liftB) ≡ β·(a, b)` modulo `p²`. -/
theorem scale_ab {p : Nat} (hp : p.Prime) {a b : Int} (hab : IsCoprime a b) :
    ∃ β : Int, ∃ i u : Nat, ¬(p : Int) ∣ β ∧ i < p + 1 ∧ u < p ∧
      liftA p i u ≡ β * a [ZMOD ((p * p : Nat) : Int)] ∧ liftB p i u ≡ β * b [ZMOD ((p * p : Nat) : Int)] ∧
      baseA p i ≡ liftA p i u [ZMOD p] ∧ baseB p i ≡ liftB p i u [ZMOD p] := by
  have hp0 : 0 < p := hp.pos
  have hP : 0 < p * p := Nat.mul_pos hp0 hp0
  have hpz : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
  have inv : ∀ x : Int, ¬(p : Int) ∣ x → ∃ β : Int, ¬(p : Int) ∣ β ∧ β * x ≡ 1 [ZMOD ((p * p : Nat) : Int)] := by
    intro x hx
    have hc : IsCoprime (p : Int) x := (Prime.coprime_iff_not_dvd hpz).mpr hx
    obtain ⟨u, v, huv⟩ := (hc.mul_left hc).symm
    refine ⟨u, fun hu => hpz.not_dvd_one ?_, Int.modEq_iff_dvd.mpr ⟨v, by push_cast; linear_combination -huv⟩⟩
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_left hu x) ⟨v * p, by ring⟩
  by_cases hb : (p : Int) ∣ b
  · have ha : ¬(p : Int) ∣ a := fun ha => not_both_dvd hp hab ⟨ha, hb⟩
    obtain ⟨β, hβ, h1⟩ := inv a ha
    have hB : p ∣ res (p * p) (β * b) := by
      have := (res_dvd (p := p) hP (Dvd.intro p rfl) (β * b)).mpr (dvd_mul_of_dvd_right hb β)
      exact Nat.dvd_of_mod_eq_zero this
    refine ⟨β, p, res (p * p) (β * b) / p, hβ, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.div_lt_of_lt_mul (res_lt hP _)
    · simp only [liftA, lt_irrefl, ite_false]; exact h1.symm
    · simp only [liftB, lt_irrefl, ite_false]
      rw [show (p : Int) * ((res (p * p) (β * b) / p : Nat) : Int) = ((res (p * p) (β * b) : Nat) : Int) by
        exact_mod_cast Nat.mul_div_cancel' hB]
      exact res_modEq hP _
    · simp only [baseA, liftA, lt_irrefl, ite_false]; exact Int.ModEq.refl _
    · simp only [baseB, liftB, lt_irrefl, ite_false]
      exact Int.modEq_iff_dvd.mpr ⟨((res (p * p) (β * b) / p : Nat) : Int), by ring⟩
  · obtain ⟨β, hβ, h1⟩ := inv b hb
    have hi : res (p * p) (β * a) % p < p := Nat.mod_lt _ hp0
    refine ⟨β, res (p * p) (β * a) % p, res (p * p) (β * a) / p, hβ, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.div_lt_of_lt_mul (res_lt hP _)
    · simp only [liftA, hi, ite_true]
      rw [natCast_split]; exact res_modEq hP _
    · simp only [liftB, hi, ite_true]; exact h1.symm
    · simp only [baseA, liftA, hi, ite_true]
      exact Int.modEq_iff_dvd.mpr ⟨((res (p * p) (β * a) / p : Nat) : Int), by ring⟩
    · simp only [baseB, liftB, hi, ite_true]; exact Int.ModEq.refl _

theorem mz {n x y : Int} (h : x ≡ y [ZMOD n]) : n ∣ x - y := Int.ModEq.dvd h.symm

theorem dvd_of_res {p : Nat} {x y : Int} (h0 : (p : Int) ∣ x) (h : x ≡ y [ZMOD p]) : (p : Int) ∣ y := by
  simpa using dvd_sub h0 (mz h)

theorem code_unit {p qrm : Nat} (hp : 0 < p) {x y : Int} (hx : code p qrm x < 2) (h : x ≡ y [ZMOD p]) :
    code p qrm y = code p qrm x := by
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have hxp : ¬(p : Int) ∣ x := by
    intro hd
    unfold code at hx
    rw [ite_f (fun h0 => by
      rw [ite_t h0] at hx; omega), ite_t ((res_zero hp).mpr hd)] at hx
    split at hx <;> omega
  have hyp : ¬(p : Int) ∣ y := fun hd => hxp (dvd_of_res hd h.symm)
  have n2 : ∀ z : Int, ¬(p : Int) ∣ z → ¬((p * p : Nat) : Int) ∣ z := fun z hz hd =>
    hz (dvd_trans ⟨(p : Int), by push_cast; ring⟩ hd)
  unfold code
  rw [ite_f (fun h0 => n2 y hyp ((res_zero hpp).mp h0)), ite_f (fun h0 => n2 x hxp ((res_zero hpp).mp h0)),
    ite_f (fun h0 => hyp ((res_zero hp).mp h0)), ite_f (fun h0 => hxp ((res_zero hp).mp h0)),
    res_eq_of_modEq h]

theorem code_le (p qrm : Nat) (x : Int) : code p qrm x ≤ 4 := by
  unfold code; split_ifs <;> omega

theorem hits_le {EM : Nat} {ws cs : List Nat}
    (h : List.Forall₂ (fun w c => w = c ∨ (w = 4 ∧ c ≤ 4)) ws cs) :
    ∀ acc, hits EM cs acc = true → hits EM ws acc = true := by
  induction h with
  | nil => intro acc h; exact h
  | @cons w c ws cs hwc _ ih =>
    intro acc hc
    rcases hwc with hwc | ⟨hw4, hc4⟩
    · rw [hwc]
      unfold hits at hc ⊢
      by_cases h4 : c = 4
      · rw [ite_t h4] at hc ⊢
        simp only [Bool.or_eq_true] at hc ⊢
        rcases hc with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (ih _ h)))
        · exact Or.inl (Or.inl (Or.inr (ih _ h)))
        · exact Or.inl (Or.inr (ih _ h))
        · exact Or.inr (ih _ h)
      · rw [ite_f h4] at hc ⊢
        exact ih _ hc
    · rw [hw4]
      unfold hits at hc ⊢
      rw [ite_t rfl]
      simp only [Bool.or_eq_true]
      by_cases h4 : c = 4
      · rw [ite_t h4] at hc
        simp only [Bool.or_eq_true] at hc
        rcases hc with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (ih _ h)))
        · exact Or.inl (Or.inl (Or.inr (ih _ h)))
        · exact Or.inl (Or.inr (ih _ h))
        · exact Or.inr (ih _ h)
      · rw [ite_f h4] at hc
        have h' := ih _ hc
        have hc3 : c < 4 := by omega
        interval_cases c
        · exact Or.inl (Or.inl (Or.inl (by simpa using h')))
        · exact Or.inl (Or.inl (Or.inr h'))
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'

theorem wid_coord {p qrm : Nat} (hp : 0 < p) {x0 x1 k : Int} (w : Int) (hx : x1 = x0 + p * w * k) :
    (if decide (code p qrm x0 < 2) || res p k == 0 then code p qrm x0 else 4) = code p qrm x1 ∨
      ((if decide (code p qrm x0 < 2) || res p k == 0 then code p qrm x0 else 4) = 4 ∧
        code p qrm x1 ≤ 4) := by
  subst hx
  by_cases hc : code p qrm x0 < 2
  · left
    rw [ite_t (by simp [hc])]
    exact (code_unit hp hc (Int.modEq_iff_dvd.mpr ⟨w * k, by ring⟩)).symm
  · by_cases hk : res p k = 0
    · left
      rw [ite_t (by simp [hk])]
      obtain ⟨m, rfl⟩ := (res_zero hp).mp hk
      exact code_congr hp (Int.modEq_iff_dvd.mpr ⟨w * m, by push_cast; ring⟩)
    · right
      rw [ite_f (by simp [hc, hk])]
      exact ⟨rfl, code_le p qrm _⟩

theorem wid_row {p qrm : Nat} {j : Int} {C : D2C} (hp : 0 < p) (H F a b w : Int) :
    List.Forall₂ (fun w c => w = c ∨ (w = 4 ∧ c ≤ 4)) (widen p (rowAt p qrm j C H F a b) (kF j C))
      (rowAt p qrm j C H (F + p * w) a b) := by
  unfold rowAt kF
  cases hs : C.sw
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold rowc
    simp only [widen]
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
    all_goals exact wid_coord hp w (by simp only [lin, sgm, GForm.re, GForm.im]; ring)
  · simp only [↓reduceIte]
    unfold rowc
    simp only [widen]
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
    all_goals exact wid_coord hp w (by simp only [lin, sgm, GForm.re, GForm.im]; ring)

theorem rowsOK_spec {p qrm : Nat} {j : Int} {C : D2C} (hp : 0 < p) {H F a b : Int}
    (h : rowsOK p qrm j C H F a b = true) :
    ∀ wf < p, hits C.EM (rowAt p qrm j C H (F + p * wf) a b) 0 = false := by
  intro wf hwf
  unfold rowsOK at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · cases hh : hits C.EM (rowAt p qrm j C H (F + p * wf) a b) 0
    · rfl
    · have := hits_le (wid_row (qrm := qrm) (j := j) (C := C) hp H F a b wf) 0 hh
      simp [this] at h
  · have := allBelow_spec h wf hwf
    simpa using this

theorem modEq_of_res {P : Nat} (hP : 0 < P) {x y : Int} (h : res P x = res P y) : x ≡ y [ZMOD P] :=
  (res_modEq hP x).symm.trans (by rw [h]; exact res_modEq hP y)

theorem natMod_modEq (p n : Nat) : ((n % p : Nat) : Int) ≡ n [ZMOD p] := by
  rw [Int.natCast_mod]; exact Int.mod_modEq _ _

theorem res_res {p : Nat} (hp : 0 < p) (x : Int) : res (p * p) x % p = res p x := by
  rw [← res_natCast]
  exact res_eq_of_modEq (modEq_down (res_modEq (Nat.mul_pos hp hp) x))

theorem eq_of_modEq_lt {p a b : Nat} (ha : a < p) (hb : b < p) (h : (a : Int) ≡ b [ZMOD p]) : a = b := by
  have := res_eq_of_modEq h
  rwa [res_natCast, res_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem sq_two {p : Nat} (hp : p.Prime) {X r : Int} (h : r * r ≡ X * X [ZMOD p]) :
    X ≡ r [ZMOD p] ∨ X ≡ -r [ZMOD p] := by
  have hpz : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
  have hd : (p : Int) ∣ (X - r) * (X + r) := by
    rw [show (X - r) * (X + r) = X * X - r * r by ring]; exact Int.ModEq.dvd h
  rcases hpz.dvd_or_dvd hd with h1 | h1
  · exact Or.inl (Int.modEq_iff_dvd.mpr h1).symm
  · exact Or.inr (Int.modEq_iff_dvd.mpr (by rw [show X - -r = X + r by ring]; exact h1)).symm

theorem sq_entry {p qrm sqT W : Nat} (hp : 0 < p) (hq : qrSqOk p qrm = true) (hsq : sqTabOk p qrm sqT W = true)
    {X : Int} (hX : ¬(p : Int) ∣ X) :
    tget sqT W (res p (X * X)) < p ∧ tget sqT W (res p (X * X)) ≠ 0 ∧
      ((tget sqT W (res p (X * X)) : Int) * tget sqT W (res p (X * X)) ≡ X * X [ZMOD p]) := by
  have hb := qr_sq hp hq hX
  have hs := allBelow_spec hsq _ (res_lt hp (X * X))
  simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hs
  obtain ⟨⟨hrlt, hr0⟩, hrr⟩ := hs
  refine ⟨hrlt, hr0, modEq_of_res hp ?_⟩
  rw [← Nat.cast_mul, res_natCast]
  exact hrr

theorem candF_mem {p qrm sqT W : Nat} (hp : p.Prime) (hq : qrSqOk p qrm = true) (hsq : sqTabOk p qrm sqT W = true)
    (F : Nat) : F % p ∈ candF p qrm sqT W (res p ((F : Int) * F)) := by
  have hp0 := hp.pos
  have hpz : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
  unfold candF
  by_cases hF : (p : Int) ∣ (F : Int)
  · rw [ite_t ((res_zero hp0).mpr (dvd_mul_of_dvd_left hF _))]
    have : F % p = 0 := Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hF)
    simp [this]
  · have hx0 : res p ((F : Int) * F) ≠ 0 := fun h0 => hF ((hpz.dvd_or_dvd ((res_zero hp0).mp h0)).elim id id)
    rw [ite_f hx0, ite_t (qr_sq hp0 hq hF)]
    obtain ⟨hrlt, hr0, hrr⟩ := sq_entry hp0 hq hsq hF
    generalize tget sqT W (res p ((F : Int) * F)) = r at hrlt hr0 hrr ⊢
    rcases sq_two hp hrr with h | h
    · have : F % p = r := eq_of_modEq_lt (Nat.mod_lt _ hp0) hrlt ((natMod_modEq p F).trans h)
      simp [this]
    · have : F % p = p - r := by
        apply eq_of_modEq_lt (Nat.mod_lt _ hp0) (by omega)
        refine (natMod_modEq p F).trans (h.trans ?_)
        rw [Nat.cast_sub hrlt.le]
        exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
      simp [this]

theorem hensel_eq {p invT W y r Hh : Nat} (hp : p.Prime) (hp2 : 2 < p) (hiv : invOk p invT W = true)
    (hrlt : r < p) (hr0 : r ≠ 0) (hlt : Hh < p * p) (hmod : Hh % p = r)
    (hsq : (Hh : Int) * Hh ≡ y [ZMOD ((p * p : Nat) : Int)]) : Hh = r + p * hstep p invT W y r := by
  have hp0 := hp.pos
  have hpne : (p : Int) ≠ 0 := by exact_mod_cast hp0.ne'
  have hH : Hh = r + p * (Hh / p) := by rw [← hmod]; exact (Nat.mod_add_div Hh p).symm
  have hk : Hh / p < p := Nat.div_lt_of_lt_mul hlt
  generalize Hh / p = k at hH hk
  subst hH
  have h1 : (y : Int) ≡ r * r + p * (2 * r * k) [ZMOD (p : Int) * p] := by
    have := hsq.symm
    push_cast at this
    exact this.trans (Int.modEq_iff_dvd.mpr ⟨-((k : Int) * k), by ring⟩)
  have hrr : r * r ≤ y + p * p := by
    have := Nat.mul_self_lt_mul_self hrlt
    omega
  obtain ⟨m, hm⟩ := Int.ModEq.dvd h1
  have hDv : ((y + p * p - r * r : Nat) : Int) = p * (2 * r * k + p * (1 - m)) := by
    rw [Nat.cast_sub hrr]; push_cast; linear_combination -hm
  have hdiv : (((y + p * p - r * r) / p : Nat) : Int) = 2 * r * k + p * (1 - m) := by
    rw [Int.natCast_div, hDv, Int.mul_ediv_cancel_left _ hpne]
  have h2r : 2 * r % p ≠ 0 := by
    intro h0
    rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h
    · have := Nat.le_of_dvd (by norm_num) h; omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) h; omega
  have hiv' := allBelow_spec hiv (2 * r % p) (Nat.mod_lt _ hp0)
  simp [h2r] at hiv'
  obtain ⟨-, hinv⟩ := hiv'
  unfold hstep
  generalize tget invT W (2 * r % p) = v at hinv ⊢
  have hinv2 : 2 * r * v % p = 1 := by simpa [Nat.mod_mul_mod] using hinv
  have e3 : ((2 * r * v : Nat) : Int) ≡ 1 [ZMOD p] := by
    have := natMod_modEq p (2 * r * v)
    rw [hinv2] at this
    exact this.symm
  have hw : (((y + p * p - r * r) / p % p * v % p : Nat) : Int) ≡ k [ZMOD p] :=
    calc (((y + p * p - r * r) / p % p * v % p : Nat) : Int)
        ≡ (((y + p * p - r * r) / p % p * v : Nat) : Int) [ZMOD p] := natMod_modEq p _
      _ = (((y + p * p - r * r) / p % p : Nat) : Int) * v := by push_cast; ring
      _ ≡ (((y + p * p - r * r) / p : Nat) : Int) * v [ZMOD p] := (natMod_modEq p _).mul_right _
      _ = (2 * r * k + p * (1 - m)) * v := by rw [hdiv]
      _ ≡ k * ((2 * r : Nat) : Int) * v [ZMOD p] :=
          Int.modEq_iff_dvd.mpr ⟨-(1 - m) * v, by push_cast; ring⟩
      _ = k * ((2 * r * v : Nat) : Int) := by push_cast; ring
      _ ≡ k * 1 [ZMOD p] := e3.mul_left _
      _ = k := mul_one _
  rw [eq_of_modEq_lt (Nat.mod_lt _ hp0) hk hw]

theorem candH_mem {p qrm sqT invT W : Nat} (hp : p.Prime) (hp2 : 2 < p) (hq : qrSqOk p qrm = true)
    (hsq : sqTabOk p qrm sqT W = true) (hiv : invOk p invT W = true) {Hh : Nat} (hlt : Hh < p * p) :
    Hh ∈ candH p qrm sqT invT W (res (p * p) ((Hh : Int) * Hh)) := by
  have hp0 := hp.pos
  have hP : 0 < p * p := Nat.mul_pos hp0 hp0
  have hpz : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
  have hy0 : res (p * p) ((Hh : Int) * Hh) % p = res p ((Hh : Int) * Hh) := res_res hp0 _
  have hY := res_modEq hP ((Hh : Int) * Hh)
  have hylt := res_lt hP ((Hh : Int) * Hh)
  generalize res (p * p) ((Hh : Int) * Hh) = y at hy0 hY hylt ⊢
  unfold candH
  by_cases hH0 : (p : Int) ∣ (Hh : Int)
  · have e0 : y % p = 0 := by rw [hy0]; exact (res_zero hp0).mpr (dvd_mul_of_dvd_left hH0 _)
    have e1 : y = 0 := by
      obtain ⟨k, hk⟩ := hH0
      apply eq_of_modEq_lt hylt hP
      refine hY.trans (Int.modEq_iff_dvd.mpr ⟨-(k * k), ?_⟩)
      rw [hk]; push_cast; ring
    rw [ite_t e0, ite_t e1]
    have hd : p ∣ Hh := Int.natCast_dvd_natCast.mp hH0
    exact List.mem_map.mpr ⟨Hh / p, List.mem_range.mpr (Nat.div_lt_of_lt_mul hlt), Nat.mul_div_cancel' hd⟩
  · have e0 : y % p ≠ 0 := by
      rw [hy0]; exact fun h0 => hH0 ((hpz.dvd_or_dvd ((res_zero hp0).mp h0)).elim id id)
    rw [ite_f e0, hy0, ite_t (qr_sq hp0 hq hH0)]
    obtain ⟨hrlt, hr0, hrr⟩ := sq_entry hp0 hq hsq hH0
    generalize tget sqT W (res p ((Hh : Int) * Hh)) = r at hrlt hr0 hrr ⊢
    have hHne : Hh ≠ 0 := fun h0 => hH0 (by rw [h0]; simp)
    rcases sq_two hp hrr with h | h
    · have hm : Hh % p = r := eq_of_modEq_lt (Nat.mod_lt _ hp0) hrlt ((natMod_modEq p Hh).trans h)
      have := hensel_eq hp hp2 hiv hrlt hr0 hlt hm hY.symm
      rw [← this]; simp
    · obtain ⟨H2, hH2⟩ : ∃ H2, H2 = p * p - Hh := ⟨_, rfl⟩
      have h2lt : H2 < p * p := by omega
      have hcast : (H2 : Int) = p * p - Hh := by rw [hH2, Nat.cast_sub hlt.le]; push_cast; ring
      have hm : H2 % p = r := by
        apply eq_of_modEq_lt (Nat.mod_lt _ hp0) hrlt
        refine (natMod_modEq p H2).trans ?_
        rw [hcast]
        calc (p : Int) * p - Hh ≡ -Hh [ZMOD p] := Int.modEq_iff_dvd.mpr ⟨-p, by ring⟩
          _ ≡ r [ZMOD p] := by simpa using h.neg
      have hsq2 : (H2 : Int) * H2 ≡ y [ZMOD ((p * p : Nat) : Int)] := by
        rw [hcast]
        refine Int.ModEq.trans ?_ hY.symm
        exact Int.modEq_iff_dvd.mpr ⟨2 * Hh - p * p, by push_cast; ring⟩
      have := hensel_eq hp hp2 hiv hrlt hr0 h2lt hm hsq2
      have hfin : Hh = p * p - (r + p * hstep p invT W y r) := by rw [← this, hH2]; omega
      rw [hfin]; simp

theorem qHF_modEq (sw : Bool) {n a b a' b' : Int} (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    (qHF sw a b).1 ≡ (qHF sw a' b').1 [ZMOD n] ∧ (qHF sw a b).2 ≡ (qHF sw a' b').2 [ZMOD n] := by
  cases sw
  · exact ⟨q2_modEq ha hb, q1_modEq ha hb⟩
  · exact ⟨q1_modEq ha hb, q2_modEq ha hb⟩

theorem qHF_scale (sw : Bool) (β a b : Int) :
    qHF sw (β * a) (β * b) = (β * β * (qHF sw a b).1, β * β * (qHF sw a b).2) := by
  cases sw <;> simp [qHF, q1_scale, q2_scale]

theorem rowAt_congr {p qrm : Nat} {j : Int} {C : D2C} (hp : 0 < p) {H F a b H' F' a' b' : Int}
    (hH : H ≡ H' [ZMOD ((p * p : Nat) : Int)]) (hF : F ≡ F' [ZMOD ((p * p : Nat) : Int)])
    (ha : a ≡ a' [ZMOD ((p * p : Nat) : Int)]) (hb : b ≡ b' [ZMOD ((p * p : Nat) : Int)]) :
    rowAt p qrm j C H F a b = rowAt p qrm j C H' F' a' b' := by
  unfold rowAt
  split
  · exact rowc_congr hp hH hF ha hb
  · exact rowc_congr hp hF hH ha hb

/-- **The check is sound**, in terms of the Hensel variable `H` and the free variable `F`. -/
theorem core {p qrm sqT invT W : Nat} {j : Int} {C : D2C} (hp : p.Prime) (hp2 : 2 < p)
    (hq : qrSqOk p qrm = true) (hsq : sqTabOk p qrm sqT W = true) (hiv : invOk p invT W = true)
    (hc : ∀ i < p + 1, chkBase p qrm j sqT invT W C i = true)
    {a b H F : Int} (hab : IsCoprime a b) (hHF : IsCoprime H F)
    (hH : -1 * H * H = (qHF C.sw a b).1) (hF : -(p : Int) * F * F = (qHF C.sw a b).2) :
    ∃ β : Int, ¬(p : Int) ∣ β ∧ hits C.EM (rowAt p qrm j C (β * H) (β * F) (β * a) (β * b)) 0 = false := by
  have hp0 : 0 < p := hp.pos
  have hP : 0 < p * p := Nat.mul_pos hp0 hp0
  have hpz : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
  have hpne : (p : Int) ≠ 0 := by exact_mod_cast hp0.ne'
  obtain ⟨β, i, u, hβ, hi, hu, hA, hB, hbA, hbB⟩ := scale_ab hp hab
  refine ⟨β, hβ, ?_⟩
  have hH' := res_modEq hP (β * H)
  have hF' := res_modEq hP (β * F)
  have hHlt := res_lt hP (β * H)
  have hFlt := res_lt hP (β * F)
  generalize res (p * p) (β * H) = H' at hH' hHlt
  generalize res (p * p) (β * F) = F' at hF' hFlt
  have qs := qHF_scale C.sw β a b
  have ql := qHF_modEq C.sw hA.symm hB.symm
  have eH : -1 * (H' : Int) * H' ≡ (qHF C.sw (liftA p i u) (liftB p i u)).1 [ZMOD ((p * p : Nat) : Int)] := by
    have h : -1 * (β * H) * (β * H) = (qHF C.sw (β * a) (β * b)).1 := by
      rw [qs]; dsimp only; linear_combination β * β * hH
    exact (((hH'.mul_left _).mul hH').trans (h ▸ Int.ModEq.refl _)).trans ql.1
  have eF : -(p : Int) * F' * F' ≡ (qHF C.sw (liftA p i u) (liftB p i u)).2 [ZMOD ((p * p : Nat) : Int)] := by
    have h : -(p : Int) * (β * F) * (β * F) = (qHF C.sw (β * a) (β * b)).2 := by
      rw [qs]; dsimp only; linear_combination β * β * hF
    exact (((hF'.mul_left _).mul hF').trans (h ▸ Int.ModEq.refl _)).trans ql.2
  have hXF : (p : Int) ∣ (qHF C.sw (liftA p i u) (liftB p i u)).2 :=
    dvd_of_res ⟨-(F' : Int) * F', by ring⟩ (modEq_down eF)
  have c0 := hc i hi
  unfold chkBase at c0
  have c1 := allBelow_spec (or_l c0 (nz_false hp0 (dvd_of_res hXF (qHF_modEq C.sw hbA hbB).2.symm))) u hu
  unfold chkLift at c1
  generalize (qHF C.sw (liftA p i u) (liftB p i u)).1 = XH at c1 eH
  generalize (qHF C.sw (liftA p i u) (liftB p i u)).2 = XF at c1 eF hXF
  obtain ⟨k0, rfl⟩ := hXF
  rw [Int.mul_ediv_cancel_left _ hpne] at c1
  have hFk : res p (-k0) = res p ((F' : Int) * F') := by
    apply res_eq_of_modEq
    have h2 : (p : Int) * (-((F' : Int) * F')) ≡ (p : Int) * k0 [ZMOD (p : Int) * p] := by
      have := eF
      push_cast at this
      rw [show (p : Int) * -((F' : Int) * F') = -(p : Int) * F' * F' by ring]
      exact this
    have h3 := (Int.ModEq.mul_left_cancel' hpne h2).neg
    rw [neg_neg] at h3
    exact h3.symm
  have hHy : res (p * p) (-XH) = res (p * p) ((H' : Int) * H') := by
    apply res_eq_of_modEq
    have := eH.neg
    rw [show -(-1 * (H' : Int) * H') = H' * H' by ring] at this
    exact this.symm
  rw [hFk, hHy] at c1
  have m1 := List.all_eq_true.mp c1 H' (candH_mem hp hp2 hq hsq hiv hHlt)
  have m2 := List.all_eq_true.mp m1 (F' % p) (candF_mem hp hq hsq F')
  have hex : (H' % p == 0 && F' % p == 0) = false := by
    by_contra hcon
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have dH : (p : Int) ∣ β * H :=
      dvd_of_res (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h1)) (modEq_down hH')
    have dF : (p : Int) ∣ β * F :=
      dvd_of_res (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h2)) (modEq_down hF')
    exact not_both_dvd hp hHF ⟨(hpz.dvd_or_dvd dH).resolve_left hβ, (hpz.dvd_or_dvd dF).resolve_left hβ⟩
  have hw := rowsOK_spec hp0 (or_l m2 hex) (F' / p) (Nat.div_lt_of_lt_mul hFlt)
  rw [natCast_split] at hw
  rw [rowAt_congr hp0 hH'.symm hF'.symm hA.symm hB.symm]
  exact hw

/-- **The check is sound**: for some unit `β`, the codes of the scaled point are in no allowed pattern. -/
theorem rows_cover {p qrm sqT invT W : Nat} {j : Int} {C : D2C} (hp : p.Prime) (hp2 : 2 < p)
    (hq : qrSqOk p qrm = true) (hsq : sqTabOk p qrm sqT W = true) (hiv : invOk p invT W = true)
    (hc : ∀ i < p + 1, chkBase p qrm j sqT invT W C i = true)
    (ht : if C.sw then C.t1 = -1 ∧ C.t2 = -p else C.t1 = -p ∧ C.t2 = -1)
    {a b M e : Int} (hab : IsCoprime a b) (hMe : IsCoprime M e)
    (h1 : C.t1 * M * M = q1 1 1 a b) (h2 : C.t2 * e * e = q2 1 1 a b) :
    ∃ β : Int, ¬(p : Int) ∣ β ∧ hits C.EM (rowc p qrm j C (β * M) (β * e) (β * a) (β * b)) 0 = false := by
  cases hs : C.sw
  · rw [hs] at ht
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨ht1, ht2⟩ := ht
    obtain ⟨β, hβ, hf⟩ := core (C := C) (H := e) (F := M) hp hp2 hq hsq hiv hc hab hMe.symm
      (by rw [hs]; simp only [qHF, Bool.false_eq_true, ↓reduceIte]; rw [← h2, ht2])
      (by rw [hs]; simp only [qHF, Bool.false_eq_true, ↓reduceIte]; rw [← h1, ht1])
    refine ⟨β, hβ, ?_⟩
    unfold rowAt at hf
    rw [hs] at hf
    simpa using hf
  · rw [hs] at ht
    simp only [↓reduceIte] at ht
    obtain ⟨ht1, ht2⟩ := ht
    obtain ⟨β, hβ, hf⟩ := core (C := C) (H := M) (F := e) hp hp2 hq hsq hiv hc hab hMe
      (by rw [hs]; simp only [qHF, ↓reduceIte]; rw [← h1, ht1])
      (by rw [hs]; simp only [qHF, ↓reduceIte]; rw [← h2, ht2])
    refine ⟨β, hβ, ?_⟩
    unfold rowAt at hf
    rw [hs] at hf
    simpa using hf


/-! ## The classes give an allowed pattern -/

/-- `z.re + s·j·z.im`, the image of `z` under `i ↦ s·j`. -/
def sgz (j : Int) (z : GaussianInt) (s : Int) : Int := z.re + s * j * z.im

/-- The pattern of the classes `κ_A`, `κ_S` (rational) and `g_T`, `g_S` (Gaussian), flipped when `f = false`. -/
def pattern (p qrm : Nat) (j : Int) (f : Bool) (KA KS : Int) (gT gS : GaussianInt) : List Nat :=
  [flipIf f (code p qrm KA), flipIf f (code p qrm KS), flipIf f (code p qrm (sgz j gT 1)),
    flipIf f (code p qrm (sgz j gT (-1))), flipIf f (code p qrm (sgz j gS 1)),
    flipIf f (code p qrm (sgz j gS (-1)))]

theorem code_cls {p qrm : Nat} (hp : p.Prime) (hm : qrMulOk p qrm = true) (hs : qrSqOk p qrm = true)
    {β : Int} (hβ : ¬(p : Int) ∣ β) {y X K : Int} (h : y ≡ X * X * (β * K) [ZMOD ((p * p : Nat) : Int)]) :
    code p qrm y = 4 ∨ code p qrm y = flipIf (bit qrm (res p β)) (code p qrm K) := by
  rw [code_congr hp.pos h, ← code_mul hp hm hβ]
  exact code_sq hp hm hs X (β * K)

theorem sgz_mul {P t : Int} (ht : P ∣ t * t + 1) (z w : GaussianInt) :
    (z * w).re + t * (z * w).im ≡ (z.re + t * z.im) * (w.re + t * w.im) [ZMOD P] := by
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨k, hk⟩ := ht
  refine ⟨z.im * w.im * k, ?_⟩
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  linear_combination (z.im * w.im) * hk

theorem sgz_cls {P t : Int} (ht : P ∣ t * t + 1) (g γ : GaussianInt) :
    (g * γ * γ).re + t * (g * γ * γ).im ≡
      (γ.re + t * γ.im) * (γ.re + t * γ.im) * (g.re + t * g.im) [ZMOD P] :=
  calc (g * γ * γ).re + t * (g * γ * γ).im
      ≡ ((g * γ).re + t * (g * γ).im) * (γ.re + t * γ.im) [ZMOD P] := sgz_mul ht _ _
    _ ≡ ((g.re + t * g.im) * (γ.re + t * γ.im)) * (γ.re + t * γ.im) [ZMOD P] :=
        (sgz_mul ht g γ).mul_right _
    _ = (γ.re + t * γ.im) * (γ.re + t * γ.im) * (g.re + t * g.im) := by ring

theorem sgm_scale (j : Int) (F : GForm) (β M e a b s : Int) :
    sgm j F (β * M) (β * e) (β * a) (β * b) s = β * sgm j F M e a b s := by
  unfold sgm GForm.re GForm.im; ring

theorem gelt {p qrm : Nat} (hp : p.Prime) (hm : qrMulOk p qrm = true) (hs : qrSqOk p qrm = true)
    {β j s : Int} (hβ : ¬(p : Int) ∣ β) (ht : ((p * p : Nat) : Int) ∣ s * j * (s * j) + 1)
    {F : GForm} {M e a b : Int} {g γ : GaussianInt}
    (hF : (⟨F.re M e a b, F.im M e a b⟩ : GaussianInt) = g * γ * γ) :
    code p qrm (sgm j F (β * M) (β * e) (β * a) (β * b) s) = 4 ∨
      code p qrm (sgm j F (β * M) (β * e) (β * a) (β * b) s) =
        flipIf (bit qrm (res p β)) (code p qrm (sgz j g s)) := by
  have hr : F.re M e a b = (g * γ * γ).re := congrArg Zsqrtd.re hF
  have hi : F.im M e a b = (g * γ * γ).im := congrArg Zsqrtd.im hF
  apply code_cls hp hm hs hβ (X := γ.re + s * j * γ.im)
  rw [sgm_scale]
  unfold sgm sgz
  rw [hr, hi]
  calc β * ((g * γ * γ).re + s * j * (g * γ * γ).im)
      ≡ β * ((γ.re + s * j * γ.im) * (γ.re + s * j * γ.im) * (g.re + s * j * g.im))
        [ZMOD ((p * p : Nat) : Int)] := (sgz_cls ht g γ).mul_left β
    _ = (γ.re + s * j * γ.im) * (γ.re + s * j * γ.im) * (β * (g.re + s * j * g.im)) := by ring

theorem relt {p qrm : Nat} (hp : p.Prime) (hm : qrMulOk p qrm = true) (hs : qrSqOk p qrm = true)
    {β : Int} (hβ : ¬(p : Int) ∣ β) {v : Int × Int × Int} {M a b K u : Int} (h : lin v M a b = K * u * u) :
    code p qrm (lin v (β * M) (β * a) (β * b)) = 4 ∨
      code p qrm (lin v (β * M) (β * a) (β * b)) = flipIf (bit qrm (res p β)) (code p qrm K) := by
  apply code_cls hp hm hs hβ (X := u)
  rw [lin_scale, h, show β * (K * u * u) = u * u * (β * K) by ring]

theorem hits_class {p qrm : Nat} {j : Int} {C : D2C} (hp : p.Prime) (hm : qrMulOk p qrm = true)
    (hs : qrSqOk p qrm = true) (hj : ((p * p : Nat) : Int) ∣ j * j + 1) {β : Int} (hβ : ¬(p : Int) ∣ β)
    {M e a b KA KS u v : Int} {gT gS γ δ : GaussianInt}
    (hTA : lin C.TA M a b = KA * u * u) (hSA : lin C.SA M a b = KS * v * v)
    (hTG : (⟨C.TG.re M e a b, C.TG.im M e a b⟩ : GaussianInt) = gT * γ * γ)
    (hSG : (⟨C.SG.re M e a b, C.SG.im M e a b⟩ : GaussianInt) = gS * δ * δ)
    (hE : ∀ f : Bool, (∀ c ∈ pattern p qrm j f KA KS gT gS, c < 4) ∧
      bit C.EM (idx (pattern p qrm j f KA KS gT gS) 0) = true) :
    hits C.EM (rowc p qrm j C (β * M) (β * e) (β * a) (β * b)) 0 = true := by
  obtain ⟨hlt, hbit⟩ := hE (bit qrm (res p β))
  have h1 : ((p * p : Nat) : Int) ∣ 1 * j * (1 * j) + 1 := by rw [show 1 * j * (1 * j) + 1 = j * j + 1 by ring]; exact hj
  have h2 : ((p * p : Nat) : Int) ∣ -1 * j * (-1 * j) + 1 := by
    rw [show -1 * j * (-1 * j) + 1 = j * j + 1 by ring]; exact hj
  apply hits_of ?_ 0 hbit
  unfold rowc pattern
  refine .cons ⟨hlt _ (by simp [pattern]), relt hp hm hs hβ hTA⟩
    (.cons ⟨hlt _ (by simp [pattern]), relt hp hm hs hβ hSA⟩
    (.cons ⟨hlt _ (by simp [pattern]), gelt hp hm hs hβ h1 hTG⟩
    (.cons ⟨hlt _ (by simp [pattern]), gelt hp hm hs hβ h2 hTG⟩
    (.cons ⟨hlt _ (by simp [pattern]), gelt hp hm hs hβ h1 hSG⟩
    (.cons ⟨hlt _ (by simp [pattern]), gelt hp hm hs hβ h2 hSG⟩ .nil)))))

/-- **The class `d = 2`, one case**: if the classes give allowed patterns, the check refutes the point. -/
theorem no_point2 {p qrm sqT invT W : Nat} {j : Int} {C : D2C} (hp : p.Prime) (hp2 : 2 < p)
    (hm : qrMulOk p qrm = true) (hs : qrSqOk p qrm = true) (hsq : sqTabOk p qrm sqT W = true)
    (hiv : invOk p invT W = true) (hj : ((p * p : Nat) : Int) ∣ j * j + 1)
    (hc : ∀ i < p + 1, chkBase p qrm j sqT invT W C i = true)
    (ht : if C.sw then C.t1 = -1 ∧ C.t2 = -p else C.t1 = -p ∧ C.t2 = -1)
    {a b M e : Int} (hab : IsCoprime a b) (hMe : IsCoprime M e)
    (h1 : C.t1 * M * M = q1 1 1 a b) (h2 : C.t2 * e * e = q2 1 1 a b)
    {KA KS u v : Int} {gT gS γ δ : GaussianInt}
    (hTA : lin C.TA M a b = KA * u * u) (hSA : lin C.SA M a b = KS * v * v)
    (hTG : (⟨C.TG.re M e a b, C.TG.im M e a b⟩ : GaussianInt) = gT * γ * γ)
    (hSG : (⟨C.SG.re M e a b, C.SG.im M e a b⟩ : GaussianInt) = gS * δ * δ)
    (hE : ∀ f : Bool, (∀ c ∈ pattern p qrm j f KA KS gT gS, c < 4) ∧
      bit C.EM (idx (pattern p qrm j f KA KS gT gS) 0) = true) : False := by
  obtain ⟨β, hβ, hf⟩ := rows_cover hp hp2 hs hsq hiv hc ht hab hMe h1 h2
  have ht' := hits_class hp hm hs hj hβ hTA hSA hTG hSG hE
  rw [hf] at ht'
  exact absurd ht' (by decide)


/-! ## Helpers for the per-prime files -/

/-- The check over all bases, from blocks of `B` bases. -/
theorem all_of_blocks {f : Nat → Bool} {B n N : Nat} (hN : N ≤ B * n)
    (h : ∀ m < n, allBelow B (fun k => f (B * m + k)) = true) : ∀ i < N, f i = true := by
  intro i hi
  have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hm : i / B < n := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; omega)
  have := allBelow_spec (h (i / B) hm) (i % B) (Nat.mod_lt _ hB)
  beta_reduce at this
  rwa [Nat.div_add_mod] at this

/-- A point of the line `B·a = A·b` with `a, b` and `A, B` coprime is `±(A, B)`. -/
theorem line_pt {a b A B : Int} (hab : IsCoprime a b) (hAB : IsCoprime A B) (h : B * a = A * b) :
    a * a = A * A ∧ b * b = B * B ∧ a * b = A * B := by
  have h1 : A ∣ a := hAB.dvd_of_dvd_mul_left ⟨b, h⟩
  have h2 : a ∣ A := hab.dvd_of_dvd_mul_left ⟨B, by linear_combination -h⟩
  have h3 : B ∣ b := hAB.symm.dvd_of_dvd_mul_left ⟨a, by linear_combination -h⟩
  have h4 : b ∣ B := hab.symm.dvd_of_dvd_mul_left ⟨A, by linear_combination h⟩
  have sq : ∀ x y : Int, x ∣ y → y ∣ x → x * x = y * y := fun x y hxy hyx => by
    rw [← Int.natAbs_mul_self' x, ← Int.natAbs_mul_self' y, Int.natAbs_eq_of_dvd_dvd hxy hyx]
  have ha := sq _ _ h2 h1
  refine ⟨ha, sq _ _ h4 h3, ?_⟩
  by_cases hA : A = 0
  · have : a = 0 := mul_self_eq_zero.mp (by rw [ha, hA, mul_zero])
    rw [this, hA, zero_mul, zero_mul]
  · exact mul_left_cancel₀ hA (by linear_combination (-a) * h + B * ha)

/-- `e·e = n` has no solution when `k² < n < (k + 1)²`. -/
theorem not_sq {e k n : Int} (hk : 0 ≤ k) (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) (h : e * e = n) :
    False := by
  have ha : e * e = |e| * |e| := (abs_mul_abs_self e).symm
  rcases le_or_gt |e| k with h3 | h3
  · nlinarith [abs_nonneg e]
  · have h4 : k + 1 ≤ |e| := h3
    nlinarith [abs_nonneg e]

theorem coprime_zero {M e : Int} (hMe : IsCoprime M e) (hM : M = 0) (he : e = 0) : False := by
  rw [hM, he] at hMe
  exact not_isUnit_zero (isCoprime_zero_left.mp hMe)

end CongruentNumberCurves.RankV2.HardPrimes
