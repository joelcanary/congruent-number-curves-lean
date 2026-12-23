# gen_class2.py — writes Class2.lean (class d = 2 of E_113, cases A and B, checked modulo 113^2).
# Usage, from scripts/rank113: python3 gen_class2.py Class2.lean.in [dev]   (dev: the four kernel checks become sorry, for fast iteration)
import sys
sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else "..")
import gen_second_descent as gsd

p = 113; P = p * p
OUT = sys.argv[1]; DEV = len(sys.argv) > 2 and sys.argv[2] == 'dev'
j = next(x for x in range(P) if (x * x + 1) % P == 0 and (7 + 8 * x) % p == 0)
Sq = sorted({x * x % P for x in range(P)})
KL = [1, -1, 2, -2, 113, -113, 226, -226]
def sqpart(x):
    return (2 if x % 4 == 0 else 1) * (113 if x % 12769 == 0 else 1)
def red(x):  # same as cl_red: x / (sq*sq) with Lean's Int.div (exact here)
    s = sqpart(x); assert x % (s * s) == 0; return x // (s * s)
def gmul(u, v): return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
KG = []
for u in [(1, 0), (0, 1), (-1, 0), (0, -1)]:
    for f1 in [(1, 0), (1, 1)]:
        for f2 in [(1, 0), (7, 8)]:
            for f3 in [(1, 0), (7, -8)]:
                KG.append(gmul(gmul(gmul(u, f1), f2), f3))
assert len(set(KG)) == 32
sets, KB = [], []
def sid(K):
    s = frozenset(K * z % P for z in Sq)
    if s not in sets: sets.append(s); KB.append(K % P)
    return sets.index(s)
def wit(K, i):
    return next(w for w in range(P) if (K - KB[i] * w * w) % P == 0)
tab, pairs = [], []
for k in KL:
    rho = red(2 * k)
    for g in KG:
        G1, G2 = g[0] + j * g[1], g[0] - j * g[1]
        Ks = [k * rho, k * G1, k * G2, rho * G1, rho * G2, G1 * G2]
        ent = []
        for K in Ks:
            i = sid(K); ent.append((i, wit(K, i)))
        pr = [q[0] for q in ent]
        if pr not in pairs: pairs.append(pr)
        tab.append((k, g, ent))
masks = [sum(1 << z for z in s) for s in sets]
assert len(sets) <= 3, len(sets)
while len(KB) < 3: KB.append(0); masks.append(1)
print("j =", j, "conjuntos", len(sets), "parejas", len(pairs), "KB", KB)

# --- Python mirror of the Lean checker (same filters, no skip conditions) ---
def q1(a, b): return a * a - b * b - 2 * a * b
def q2(a, b): return a * a - b * b + 2 * a * b
def bit(m, x): return (m >> x) & 1 == 1
def noPair(pv): return not any(all(bit(masks[i], v) for i, v in zip(pr, pv)) for pr in pairs)
def prods(vA, vS, g1, g2): return [x % P for x in (vA * vS, vA * g1, vA * g2, vS * g1, vS * g2, g1 * g2)]
def tupA(a, M, E):
    return noPair(prods(M + a + 1, -M + a + 1, (3 + 4 * j) * M + (-113 * j) * E + (13 - 5 * j) * (a + j),
                        (3 - 4 * j) * M + (113 * j) * E + (13 + 5 * j) * (a - j)))
def tupB(a, M, E):
    return noPair(prods(113 * M + 7 * a + 11, -113 * M + 7 * a + 11,
                        (-113 * j) * M + (3 - 4 * j) * E + (-13 - 5 * j) * (a + j),
                        (113 * j) * M + (3 + 4 * j) * E + (-13 + 5 * j) * (a - j)))
nA = nB = 0
for a in range(P):
    if q2(a, 1) % 113: continue
    for M in range(P):
        if (-M * M - q1(a, 1)) % P: continue
        for E in range(113):
            if (-113 * E * E - q2(a, 1)) % P: continue
            nA += 1; assert tupA(a, M, E), (a, M, E)
for a in range(P):
    if q1(a, 1) % 113: continue
    for M in range(113):
        if (-113 * M * M - q1(a, 1)) % P: continue
        for E in range(P):
            if (-E * E - q2(a, 1)) % P: continue
            nB += 1; assert tupB(a, M, E), (a, M, E)
print("tuplas A", nA, "B", nB, "todas muertas")

# --- dead cases (G, t) from gen_second_descent ---
dead, uses = [], []
LIVE = {(1, 1), (1, -1), (113, 1), (113, -1)}
for G in (1, 113):
    for t0 in (1, 2, 4):
        for t in (t0, -t0):
            if (G, t) in LIVE:
                br = "Or.inl" if G == 1 else "Or.inr"
                if t < 0:
                    uses.append(f"  · exact ⟨a, b, hab, {br} ⟨by linear_combination h1, by linear_combination h2⟩⟩")
                else:
                    uses.append(f"  · exact ⟨b, -a, hab.symm.neg_right, {br} ⟨by rw [c2_q1_rot]; linear_combination -h1,\n"
                                f"      by rw [c2_q2_rot]; linear_combination -h2⟩⟩")
            else:
                name, pp, text = gsd.case(113, 2, 1, 1, 113, G, t)
                dead.append(text.replace("theorem case_", "theorem c2_case_"))
                uses.append(f"  · exact (c2_case_{name[5:]} a b M e (not_both_dvd (p := {pp}) (by norm_num) hab)\n"
                            f"      (not_both_dvd (p := {pp}) (by norm_num) hMe) (by linear_combination h1)\n"
                            f"      (by linear_combination h2)).elim")

def L(xs): return "[" + ", ".join(map(str, xs)) + "]"
def pairL(g): return f"({g[0]}, {g[1]})"
def entL(ent): return "(" + ", ".join(f"({i}, {w})" for i, w in ent) + ")"
KDEC = "sorry" if DEV else "decide +kernel"
data = f"""
/-! ## Data (computed by `gen_class2.py`) -/

/-- `j² ≡ -1 (mod 113²)` and `7 + 8j ≡ 0 (mod 113)`: the embedding `i ↦ j` kills `π = 7 + 8i`. -/
def c2_j : Int := {j}

def c2_KL : List Int := [1, -1, 2, -2, 113, -113, 226, -226]

/-- As `cl_sq` / `cl_red` in `ClassLemma.lean`. -/
def c2_sq (x : ℤ) : ℤ := (if (4 : ℤ) ∣ x then 2 else 1) * (if (12769 : ℤ) ∣ x then 113 else 1)

def c2_red (x : ℤ) : ℤ := x / (c2_sq x * c2_sq x)

/-- The 32 Gaussian classes `iᵘ·(1+i)^a·π^b·π̄^c`, `π = 7 + 8i`, as pairs `(re, im)`. -/
def c2_KG : List (Int × Int) := [{", ".join(pairL(g) for g in KG)}]

/-- Mask `i` is the set `c2_KB[i]·□` modulo `113²`. -/
def c2_KB : List Int := {L(KB)}

def c2_masks : List Nat := {L(masks)}

/-- The mask patterns of the six products, over all pairs of classes `(κ_A, κ_G)`. -/
def c2_pairs : List (List Nat) := [{", ".join(L(pr) for pr in pairs)}]

abbrev C2E6 := (Nat × Int) × (Nat × Int) × (Nat × Int) × (Nat × Int) × (Nat × Int) × (Nat × Int)

set_option maxHeartbeats 8000000 in
/-- For each `(κ, g)`: six slots `(i, w)` with `K ≡ c2_KB[i]·w² (mod 113²)`. -/
def c2_tab : List (Int × (Int × Int) × C2E6) := [
  {(","+chr(10)+"  ").join(f"({k}, {pairL(g)}, {entL(ent)})" for k, g, ent in tab)}]
"""

static = r"""
/-! ## The checker -/

def c2_prods (vA vS g1 g2 : Int) : List Nat :=
  [res 12769 (vA * vS), res 12769 (vA * g1), res 12769 (vA * g2), res 12769 (vS * g1),
    res 12769 (vS * g2), res 12769 (g1 * g2)]

/-- No pattern of `c2_pairs` has all six products in its masks. -/
def c2_noPair (pv : List Nat) : Bool :=
  !(c2_pairs.any fun pr => (pr.zip pv).all fun q => bit (c2_masks.getD q.1 0) q.2)

/-- Case A, normalized `b = 1`: `T_A = M + a + 1`, `S_A = -M + a + 1`, `T_G` at `i ↦ ±j`. -/
def c2_tupA (a M E : Int) : Bool :=
  c2_noPair (c2_prods (M + a + 1) (-M + a + 1)
    ((3 + 4 * c2_j) * M + (-113 * c2_j) * E + (13 - 5 * c2_j) * (a + c2_j))
    ((3 - 4 * c2_j) * M + (113 * c2_j) * E + (13 + 5 * c2_j) * (a - c2_j)))

/-- Case A: `-M² = q1(a, 1)`, `-113e² = q2(a, 1)` modulo `113²` (`e` only matters modulo `113`). -/
def c2_chkA : Bool :=
  allBelow 113 fun a0 => res 113 (q2 1 1 (a0 : Int) 1) != 0 || allBelow 113 fun a1 =>
    allBelow 113 fun M0 =>
      res 113 (-1 * (M0 : Int) * (M0 : Int) - q1 1 1 ((a0 : Int) + 113 * (a1 : Int)) 1) != 0 ||
      allBelow 113 fun M1 =>
        res 12769 (-1 * ((M0 : Int) + 113 * (M1 : Int)) * ((M0 : Int) + 113 * (M1 : Int)) -
          q1 1 1 ((a0 : Int) + 113 * (a1 : Int)) 1) != 0 ||
        allBelow 113 fun E =>
          res 12769 (-113 * (E : Int) * (E : Int) - q2 1 1 ((a0 : Int) + 113 * (a1 : Int)) 1) != 0 ||
          c2_tupA ((a0 : Int) + 113 * (a1 : Int)) ((M0 : Int) + 113 * (M1 : Int)) (E : Int)

/-- Case B (`M = 113M'`), normalized `b = 1`. -/
def c2_tupB (a M E : Int) : Bool :=
  c2_noPair (c2_prods (113 * M + 7 * a + 11) (-113 * M + 7 * a + 11)
    ((-113 * c2_j) * M + (3 - 4 * c2_j) * E + (-13 - 5 * c2_j) * (a + c2_j))
    ((113 * c2_j) * M + (3 + 4 * c2_j) * E + (-13 + 5 * c2_j) * (a - c2_j)))

/-- Case B: `-113M'² = q1(a, 1)`, `-e² = q2(a, 1)` modulo `113²` (`M'` only matters modulo `113`). -/
def c2_chkB : Bool :=
  allBelow 113 fun a0 => res 113 (q1 1 1 (a0 : Int) 1) != 0 || allBelow 113 fun a1 =>
    allBelow 113 fun M =>
      res 12769 (-113 * (M : Int) * (M : Int) - q1 1 1 ((a0 : Int) + 113 * (a1 : Int)) 1) != 0 ||
      allBelow 113 fun E0 =>
        res 113 (-1 * (E0 : Int) * (E0 : Int) - q2 1 1 ((a0 : Int) + 113 * (a1 : Int)) 1) != 0 ||
        allBelow 113 fun E1 =>
          res 12769 (-1 * ((E0 : Int) + 113 * (E1 : Int)) * ((E0 : Int) + 113 * (E1 : Int)) -
            q2 1 1 ((a0 : Int) + 113 * (a1 : Int)) 1) != 0 ||
          c2_tupB ((a0 : Int) + 113 * (a1 : Int)) (M : Int) ((E0 : Int) + 113 * (E1 : Int))

def c2_maskOk (i : Nat) : Bool :=
  allBelow 12769 fun z => bit (c2_masks.getD i 0) (res 12769 (c2_KB.getD i 0 * (z : Int) * (z : Int)))

def c2_slotOk (K : Int) (q : Nat × Int) : Bool :=
  decide (q.1 < 3) && (K - c2_KB.getD q.1 0 * q.2 * q.2) % 12769 == 0

def c2_entryOk (κ : Int) (g : Int × Int) (t : C2E6) : Bool :=
  c2_pairs.contains [t.1.1, t.2.1.1, t.2.2.1.1, t.2.2.2.1.1, t.2.2.2.2.1.1, t.2.2.2.2.2.1] &&
  c2_slotOk (κ * c2_red (2 * κ)) t.1 &&
  c2_slotOk (κ * (g.1 + c2_j * g.2)) t.2.1 &&
  c2_slotOk (κ * (g.1 - c2_j * g.2)) t.2.2.1 &&
  c2_slotOk (c2_red (2 * κ) * (g.1 + c2_j * g.2)) t.2.2.2.1 &&
  c2_slotOk (c2_red (2 * κ) * (g.1 - c2_j * g.2)) t.2.2.2.2.1 &&
  c2_slotOk ((g.1 + c2_j * g.2) * (g.1 - c2_j * g.2)) t.2.2.2.2.2

def c2_tabOk : Bool :=
  c2_KL.all fun κ => c2_KG.all fun g =>
    c2_tab.any fun t => t.1 == κ && t.2.1 == g && c2_entryOk κ g t.2.2

theorem c2_chkA_ok : c2_chkA = true := by @KDEC@

theorem c2_chkB_ok : c2_chkB = true := by @KDEC@

theorem c2_masks_ok : allBelow 3 c2_maskOk = true := by @KDEC@

theorem c2_tab_ok : c2_tabOk = true := by @KDEC@

/-! ## Soundness of the checker -/

theorem c2_prime113 : Prime (113 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem c2_res0 {n : ℕ} {x : ℤ} (h : ((x : ℤ) : ZMod n) = 0) : res n x = 0 := by
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd x n).mp h
  simp [res, Int.emod_eq_zero_of_dvd h']

theorem c2_down {x y : ℤ} (h : ((x : ℤ) : ZMod 12769) = ((y : ℤ) : ZMod 12769)) :
    ((x : ℤ) : ZMod 113) = ((y : ℤ) : ZMod 113) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  exact dvd_trans (by norm_num) h

theorem c2_up {x y : ℤ} (h : ((x : ℤ) : ZMod 113) = ((y : ℤ) : ZMod 113)) :
    ((113 * x : ℤ) : ZMod 12769) = ((113 * y : ℤ) : ZMod 12769) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by push_cast at hk ⊢; linear_combination 113 * hk⟩

theorem c2_rep (n : ℕ) [NeZero n] (x : ℤ) :
    ∃ A : ℕ, A < n ∧ (((A : ℤ) : ℤ) : ZMod n) = ((x : ℤ) : ZMod n) := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x hn.ne'
  refine ⟨(x % (n : ℤ)).toNat, ?_, ?_⟩
  · rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0]
    exact Int.emod_lt_of_pos x hn
  · rw [Int.toNat_of_nonneg h0]
    exact ZMod.intCast_mod x n

theorem c2_split {A : ℕ} (h : A < 12769) :
    ∃ a0 a1 : ℕ, a0 < 113 ∧ a1 < 113 ∧ ((a0 : ℤ) + 113 * (a1 : ℤ)) = (A : ℤ) :=
  ⟨A % 113, A / 113, Nat.mod_lt _ (by norm_num), by omega, by push_cast; omega⟩

theorem c2_q1_sc {R : Type*} [CommRing R] {X Y a b β : R} (hX : X = a * β) (hY : Y = b * β) :
    1 * (X * X - Y * Y) - 2 * 1 * X * Y = β * β * (1 * (a * a - b * b) - 2 * 1 * a * b) := by
  subst hX hY; ring

theorem c2_q2_sc {R : Type*} [CommRing R] {X Y a b β : R} (hX : X = a * β) (hY : Y = b * β) :
    1 * (X * X - Y * Y) + 2 * 1 * X * Y = β * β * (1 * (a * a - b * b) + 2 * 1 * a * b) := by
  subst hX hY; ring

theorem c2_sq_sc {R : Type*} [CommRing R] {X m β : R} (hX : X = m * β) : X * X = β * β * (m * m) := by
  subst hX; ring

theorem c2_sq113 {R : Type*} [CommRing R] {X m β : R} (h : 113 * X = 113 * (m * β)) :
    113 * X * X = 113 * (β * β * (m * m)) := by
  linear_combination (X + m * β) * h

theorem c2_gauss {R : Type*} [CommRing R] (J k1 k2 x y : R) (hJ : J * J = -1) :
    (k1 * (x * x - y * y) - k2 * (2 * x * y)) + J * (k1 * (2 * x * y) + k2 * (x * x - y * y)) =
      (k1 + J * k2) * ((x + J * y) * (x + J * y)) := by
  linear_combination (-(k1 * y * y + 2 * k2 * x * y + J * k2 * y * y)) * hJ

theorem c2_hJ : ((c2_j : ℤ) : ZMod 12769) * ((c2_j : ℤ) : ZMod 12769) = -1 := by
  have h : ((c2_j * c2_j + 1 : ℤ) : ZMod 12769) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num [c2_j])
  push_cast at h
  linear_combination h

/-- A product `K·W²` lies in mask `i` when `K ≡ c2_KB[i]·w²`. -/
theorem c2_slot {q : ℕ × ℤ} {K X : ℤ} {W : ZMod 12769} (hq : c2_slotOk K q = true)
    (hX : ((X : ℤ) : ZMod 12769) = ((K : ℤ) : ZMod 12769) * W ^ 2) :
    bit (c2_masks.getD q.1 0) (res 12769 X) = true := by
  simp only [c2_slotOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  obtain ⟨hi, hK⟩ := hq
  have hm : c2_maskOk q.1 = true := allBelow_spec c2_masks_ok q.1 hi
  have hK' : ((K : ℤ) : ZMod 12769) =
      ((c2_KB.getD q.1 0 : ℤ) : ZMod 12769) * (q.2 : ZMod 12769) * (q.2 : ZMod 12769) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (K - c2_KB.getD q.1 0 * q.2 * q.2) 12769).mpr
      (by exact_mod_cast Int.dvd_of_emod_eq_zero hK)
    push_cast at h
    linear_combination h
  have hz : bit (c2_masks.getD q.1 0) (res 12769 (c2_KB.getD q.1 0 *
      ((((q.2 : ZMod 12769) * W).val : ℕ) : ℤ) * ((((q.2 : ZMod 12769) * W).val : ℕ) : ℤ))) = true :=
    allBelow_spec hm _ (ZMod.val_lt _)
  have hres : res 12769 X = res 12769 (c2_KB.getD q.1 0 *
      ((((q.2 : ZMod 12769) * W).val : ℕ) : ℤ) * ((((q.2 : ZMod 12769) * W).val : ℕ) : ℤ)) := by
    unfold res
    congr 1
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, hX, hK']
    ring
  rw [hres]
  exact hz

theorem c2_entry {κ : ℤ} {g : ℤ × ℤ} (hκ : κ ∈ c2_KL) (hg : g ∈ c2_KG) :
    ∃ s : C2E6, c2_entryOk κ g s = true := by
  have h := c2_tab_ok
  simp only [c2_tabOk, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨t, -, -, h3⟩ := h κ hκ g hg
  exact ⟨t.2.2, h3⟩

/-- The common end of both cases: the four values have the classes `κ`, `red(2κ)`, `g` (read at `±j`),
up to the common factor `β`, so the pattern of `(κ, g)` is in `c2_pairs` and `c2_noPair` fails. -/
theorem c2_noPair_false {vA vS g1 g2 β κ u v x y : ℤ} {g : ℤ × ℤ} (hκ : κ ∈ c2_KL) (hg : g ∈ c2_KG)
    (hvA : ((vA : ℤ) : ZMod 12769) = β * (κ * u * u))
    (hvS : ((vS : ℤ) : ZMod 12769) = β * (c2_red (2 * κ) * v * v))
    (hg1 : ((g1 : ℤ) : ZMod 12769) = β * ((g.1 + c2_j * g.2) * ((x + c2_j * y) * (x + c2_j * y))))
    (hg2 : ((g2 : ℤ) : ZMod 12769) = β * ((g.1 - c2_j * g.2) * ((x - c2_j * y) * (x - c2_j * y)))) :
    c2_noPair (c2_prods vA vS g1 g2) = false := by
  obtain ⟨t, ht⟩ := c2_entry hκ hg
  simp only [c2_entryOk, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨hp, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := ht
  have B1 := c2_slot s1 (X := vA * vS) (W := (β : ZMod 12769) * u * v) (by
    push_cast
    linear_combination (vS : ZMod 12769) * hvA + ((β : ZMod 12769) * (κ * u * u)) * hvS)
  have B2 := c2_slot s2 (X := vA * g1) (W := (β : ZMod 12769) * u * (x + c2_j * y)) (by
    push_cast
    linear_combination (g1 : ZMod 12769) * hvA + ((β : ZMod 12769) * (κ * u * u)) * hg1)
  have B3 := c2_slot s3 (X := vA * g2) (W := (β : ZMod 12769) * u * (x - c2_j * y)) (by
    push_cast
    linear_combination (g2 : ZMod 12769) * hvA + ((β : ZMod 12769) * (κ * u * u)) * hg2)
  have B4 := c2_slot s4 (X := vS * g1) (W := (β : ZMod 12769) * v * (x + c2_j * y)) (by
    push_cast
    linear_combination (g1 : ZMod 12769) * hvS +
      ((β : ZMod 12769) * (c2_red (2 * κ) * v * v)) * hg1)
  have B5 := c2_slot s5 (X := vS * g2) (W := (β : ZMod 12769) * v * (x - c2_j * y)) (by
    push_cast
    linear_combination (g2 : ZMod 12769) * hvS +
      ((β : ZMod 12769) * (c2_red (2 * κ) * v * v)) * hg2)
  have B6 := c2_slot s6 (X := g1 * g2)
    (W := (β : ZMod 12769) * (x + c2_j * y) * (x - c2_j * y)) (by
    push_cast
    linear_combination (g2 : ZMod 12769) * hg1 +
      ((β : ZMod 12769) * ((g.1 + c2_j * g.2) * ((x + c2_j * y) * (x + c2_j * y)))) * hg2)
  have hall : (c2_pairs.any fun pr => (pr.zip (c2_prods vA vS g1 g2)).all
      fun q => bit (c2_masks.getD q.1 0) q.2) = true := by
    rw [List.any_eq_true]
    refine ⟨[t.1.1, t.2.1.1, t.2.2.1.1, t.2.2.2.1.1, t.2.2.2.2.1.1, t.2.2.2.2.2.1], by simpa using hp, ?_⟩
    simp only [c2_prods, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true]
    exact ⟨B1, B2, B3, B4, B5, B6⟩
  unfold c2_noPair
  rw [hall]
  rfl

theorem c2_tupA_false {A' Mn E a b M e β κ u v x y : ℤ} {g : ℤ × ℤ} (hκ : κ ∈ c2_KL) (hg : g ∈ c2_KG)
    (hA : ((A' : ℤ) : ZMod 12769) = a * β) (hM : ((Mn : ℤ) : ZMod 12769) = M * β)
    (hE : (113 : ZMod 12769) * E = 113 * (e * β)) (hb : (b : ZMod 12769) * β = 1)
    (hT : M + a + b = κ * u * u) (hS : -M + a + b = c2_red (2 * κ) * v * v)
    (hre : 3 * M + 13 * a + 5 * b = g.1 * (x * x - y * y) - g.2 * (2 * x * y))
    (him : 4 * M - 113 * e - 5 * a + 13 * b = g.1 * (2 * x * y) + g.2 * (x * x - y * y)) :
    c2_tupA A' Mn E = false := by
  have hJ := c2_hJ
  set J : ZMod 12769 := ((c2_j : ℤ) : ZMod 12769) with hJdef
  have hT' := congrArg (Int.cast : ℤ → ZMod 12769) hT
  have hS' := congrArg (Int.cast : ℤ → ZMod 12769) hS
  have hre' := congrArg (Int.cast : ℤ → ZMod 12769) hre
  have him' := congrArg (Int.cast : ℤ → ZMod 12769) him
  push_cast at hT' hS' hre' him'
  have hTG1 : (3 * (M : ZMod 12769) + 13 * a + 5 * b) + J * (4 * M - 113 * e - 5 * a + 13 * b) =
      (g.1 + J * g.2) * ((x + J * y) * (x + J * y)) := by
    linear_combination hre' + J * him' + c2_gauss J (g.1 : ZMod 12769) g.2 x y hJ
  have hTG2 : (3 * (M : ZMod 12769) + 13 * a + 5 * b) - J * (4 * M - 113 * e - 5 * a + 13 * b) =
      (g.1 - J * g.2) * ((x - J * y) * (x - J * y)) := by
    linear_combination hre' - J * him' +
      c2_gauss (-J) (g.1 : ZMod 12769) g.2 x y (by linear_combination hJ)
  unfold c2_tupA
  apply c2_noPair_false hκ hg (β := β) (u := u) (v := v) (x := x) (y := y)
  · push_cast
    linear_combination hM + hA - hb + (β : ZMod 12769) * hT'
  · push_cast
    linear_combination -hM + hA - hb + (β : ZMod 12769) * hS'
  · push_cast
    rw [← hJdef]
    linear_combination (3 + 4 * J) * hM - J * hE + (13 - 5 * J) * hA - (13 - 5 * J) * J * hb +
      (β : ZMod 12769) * hTG1 - 5 * (b : ZMod 12769) * β * hJ
  · push_cast
    rw [← hJdef]
    linear_combination (3 - 4 * J) * hM + J * hE + (13 + 5 * J) * hA + (13 + 5 * J) * J * hb +
      (β : ZMod 12769) * hTG2 - 5 * (b : ZMod 12769) * β * hJ

theorem c2_tupB_false {A' Mn E a b M e β κ u v x y : ℤ} {g : ℤ × ℤ} (hκ : κ ∈ c2_KL) (hg : g ∈ c2_KG)
    (hA : ((A' : ℤ) : ZMod 12769) = a * β) (hM : (113 : ZMod 12769) * Mn = 113 * (M * β))
    (hE : ((E : ℤ) : ZMod 12769) = e * β) (hb : (b : ZMod 12769) * β = 1)
    (hT : 113 * M + 7 * a + 11 * b = κ * u * u) (hS : -113 * M + 7 * a + 11 * b = c2_red (2 * κ) * v * v)
    (hre : 3 * e - 13 * a + 5 * b = g.1 * (x * x - y * y) - g.2 * (2 * x * y))
    (him : -113 * M - 4 * e - 5 * a - 13 * b = g.1 * (2 * x * y) + g.2 * (x * x - y * y)) :
    c2_tupB A' Mn E = false := by
  have hJ := c2_hJ
  set J : ZMod 12769 := ((c2_j : ℤ) : ZMod 12769) with hJdef
  have hT' := congrArg (Int.cast : ℤ → ZMod 12769) hT
  have hS' := congrArg (Int.cast : ℤ → ZMod 12769) hS
  have hre' := congrArg (Int.cast : ℤ → ZMod 12769) hre
  have him' := congrArg (Int.cast : ℤ → ZMod 12769) him
  push_cast at hT' hS' hre' him'
  have hTG1 : (3 * (e : ZMod 12769) - 13 * a + 5 * b) + J * (-113 * M - 4 * e - 5 * a - 13 * b) =
      (g.1 + J * g.2) * ((x + J * y) * (x + J * y)) := by
    linear_combination hre' + J * him' + c2_gauss J (g.1 : ZMod 12769) g.2 x y hJ
  have hTG2 : (3 * (e : ZMod 12769) - 13 * a + 5 * b) - J * (-113 * M - 4 * e - 5 * a - 13 * b) =
      (g.1 - J * g.2) * ((x - J * y) * (x - J * y)) := by
    linear_combination hre' - J * him' +
      c2_gauss (-J) (g.1 : ZMod 12769) g.2 x y (by linear_combination hJ)
  unfold c2_tupB
  apply c2_noPair_false hκ hg (β := β) (u := u) (v := v) (x := x) (y := y)
  · push_cast
    linear_combination hM + 7 * hA - 11 * hb + (β : ZMod 12769) * hT'
  · push_cast
    linear_combination -hM + 7 * hA - 11 * hb + (β : ZMod 12769) * hS'
  · push_cast
    rw [← hJdef]
    linear_combination (-J) * hM + (3 - 4 * J) * hE + (-13 - 5 * J) * hA + (13 + 5 * J) * J * hb +
      (β : ZMod 12769) * hTG1 - 5 * (b : ZMod 12769) * β * hJ
  · push_cast
    rw [← hJdef]
    linear_combination J * hM + (3 + 4 * J) * hE + (-13 + 5 * J) * hA + (-13 + 5 * J) * J * hb +
      (β : ZMod 12769) * hTG2 - 5 * (b : ZMod 12769) * β * hJ

theorem c2_b_unit {a b c : ℤ} (hab : IsCoprime a b)
    (h : 113 * c = a * a - b * b + 2 * a * b ∨ 113 * c = a * a - b * b - 2 * a * b) :
    ¬ (113 : ℤ) ∣ b := by
  rintro ⟨l, rfl⟩
  apply not_both_dvd (p := 113) (by norm_num) hab
  refine ⟨?_, by exact_mod_cast dvd_mul_right (113 : ℤ) l⟩
  have ha : (113 : ℤ) ∣ a * a := by
    rcases h with h | h
    · exact ⟨c + 113 * l * l - 2 * a * l, by linear_combination -h⟩
    · exact ⟨c + 113 * l * l + 2 * a * l, by linear_combination -h⟩
  exact_mod_cast (c2_prime113.dvd_mul.mp ha).elim id id

theorem c2_inv_b {b : ℤ} (hb : ¬ (113 : ℤ) ∣ b) :
    ∃ β : ℤ, ((b * β : ℤ) : ZMod 12769) = ((1 : ℤ) : ZMod 12769) := by
  have h113 : IsCoprime (113 : ℤ) b := (Prime.coprime_iff_not_dvd c2_prime113).mpr hb
  obtain ⟨μ, β, h⟩ := h113.mul_left h113
  refine ⟨β, ?_⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 12769) h
  have h0 : (113 : ZMod 12769) * 113 = 0 := by decide
  push_cast at h' ⊢
  linear_combination h' - (μ : ZMod 12769) * h0

/-- Case A of class 2: `-M² = q1(a, b)`, `-113e² = q2(a, b)` with the classes of `T_A, S_A, T_G`. -/
theorem c2_caseA {a b M e : ℤ} (hab : IsCoprime a b)
    (h1 : -1 * M * M = q1 1 1 a b) (h2 : -113 * e * e = q2 1 1 a b)
    {κ u v : ℤ} (hκ : κ ∈ c2_KL) (hT : M + a + b = κ * u * u)
    (hS : -M + a + b = c2_red (2 * κ) * v * v)
    {g : ℤ × ℤ} {x y : ℤ} (hg : g ∈ c2_KG)
    (hre : 3 * M + 13 * a + 5 * b = g.1 * (x * x - y * y) - g.2 * (2 * x * y))
    (him : 4 * M - 113 * e - 5 * a + 13 * b = g.1 * (2 * x * y) + g.2 * (x * x - y * y)) :
    False := by
  simp only [q1, q2] at h1 h2
  obtain ⟨β, hbI⟩ := c2_inv_b (c2_b_unit hab (c := -e * e) (Or.inl (by linear_combination h2)))
  obtain ⟨A, hA, hAe⟩ := c2_rep 12769 (a * β)
  obtain ⟨a0, a1, ha0, ha1, hAs⟩ := c2_split hA
  obtain ⟨Mn, hMn, hMe⟩ := c2_rep 12769 (M * β)
  obtain ⟨M0, M1, hM0, hM1, hMs⟩ := c2_split hMn
  obtain ⟨E, hE, hEe⟩ := c2_rep 113 (e * β)
  have h113 : (113 : ZMod 113) = 0 := by decide
  have hAI : ((((a0 : ℤ) + 113 * (a1 : ℤ) : ℤ)) : ZMod 12769) = ((a * β : ℤ) : ZMod 12769) := by
    rw [hAs]; exact hAe
  have hMI : ((((M0 : ℤ) + 113 * (M1 : ℤ) : ℤ)) : ZMod 12769) = ((M * β : ℤ) : ZMod 12769) := by
    rw [hMs]; exact hMe
  have hAP := hAI; push_cast at hAP
  have hMP := hMI; push_cast at hMP
  have hA113 := c2_down hAI; push_cast at hA113
  have hM113 := c2_down hMI; push_cast at hM113
  have hbP := hbI; push_cast at hbP
  have hb113 := c2_down hbI; push_cast at hb113
  have hEP := c2_up hEe; push_cast at hEP
  have hza0 : ((a0 : ℕ) : ZMod 113) = a * β := by linear_combination hA113 - (a1 : ZMod 113) * h113
  have hM0' : ((M0 : ℕ) : ZMod 113) = M * β := by linear_combination hM113 - (M1 : ZMod 113) * h113
  have h1P := congrArg (Int.cast : ℤ → ZMod 12769) h1
  have h2P := congrArg (Int.cast : ℤ → ZMod 12769) h2
  have h1Q := congrArg (Int.cast : ℤ → ZMod 113) h1
  have h2Q := congrArg (Int.cast : ℤ → ZMod 113) h2
  push_cast at h1P h2P h1Q h2Q
  have k := allBelow_spec c2_chkA_ok a0 ha0
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at k
  rcases k with k | k
  · refine k (c2_res0 ?_)
    simp only [q2]; push_cast
    linear_combination c2_q2_sc hza0 hb113.symm - (β : ZMod 113) * β * h2Q -
      (β : ZMod 113) * β * e * e * h113
  have k := allBelow_spec k a1 ha1
  have k := allBelow_spec k M0 hM0
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at k
  rcases k with k | k
  · refine k (c2_res0 ?_)
    simp only [q1]; push_cast
    linear_combination -(c2_sq_sc hM0') - c2_q1_sc hA113 hb113.symm + (β : ZMod 113) * β * h1Q
  have k := allBelow_spec k M1 hM1
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at k
  rcases k with k | k
  · refine k (c2_res0 ?_)
    simp only [q1]; push_cast
    linear_combination -(c2_sq_sc hMP) - c2_q1_sc hAP hbP.symm + (β : ZMod 12769) * β * h1P
  have k := allBelow_spec k E hE
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at k
  rcases k with k | k
  · refine k (c2_res0 ?_)
    simp only [q2]; push_cast
    linear_combination -(c2_sq113 hEP) - c2_q2_sc hAP hbP.symm + (β : ZMod 12769) * β * h2P
  rw [c2_tupA_false hκ hg (A' := (a0 : ℤ) + 113 * (a1 : ℤ)) (Mn := (M0 : ℤ) + 113 * (M1 : ℤ)) (E := (E : ℤ))
    (a := a) (b := b) (M := M) (e := e) (β := β) (by rw [hAI]; push_cast; ring)
    (by rw [hMI]; push_cast; ring) (by push_cast; linear_combination hEP) hbP hT hS hre him] at k
  exact Bool.false_ne_true k

/-- Case B of class 2 (`M = 113M'`): `-113M'² = q1(a, b)`, `-e² = q2(a, b)`. -/
theorem c2_caseB {a b M e : ℤ} (hab : IsCoprime a b)
    (h1 : -113 * M * M = q1 1 1 a b) (h2 : -1 * e * e = q2 1 1 a b)
    {κ u v : ℤ} (hκ : κ ∈ c2_KL) (hT : 113 * M + 7 * a + 11 * b = κ * u * u)
    (hS : -113 * M + 7 * a + 11 * b = c2_red (2 * κ) * v * v)
    {g : ℤ × ℤ} {x y : ℤ} (hg : g ∈ c2_KG)
    (hre : 3 * e - 13 * a + 5 * b = g.1 * (x * x - y * y) - g.2 * (2 * x * y))
    (him : -113 * M - 4 * e - 5 * a - 13 * b = g.1 * (2 * x * y) + g.2 * (x * x - y * y)) :
    False := by
  simp only [q1, q2] at h1 h2
  obtain ⟨β, hbI⟩ := c2_inv_b (c2_b_unit hab (c := -M * M) (Or.inr (by linear_combination h1)))
  obtain ⟨A, hA, hAe⟩ := c2_rep 12769 (a * β)
  obtain ⟨a0, a1, ha0, ha1, hAs⟩ := c2_split hA
  obtain ⟨Mn, hMn, hMe⟩ := c2_rep 113 (M * β)
  obtain ⟨En, hEn, hEe⟩ := c2_rep 12769 (e * β)
  obtain ⟨E0, E1, hE0, hE1, hEs⟩ := c2_split hEn
  have h113 : (113 : ZMod 113) = 0 := by decide
  have hAI : ((((a0 : ℤ) + 113 * (a1 : ℤ) : ℤ)) : ZMod 12769) = ((a * β : ℤ) : ZMod 12769) := by
    rw [hAs]; exact hAe
  have hEI : ((((E0 : ℤ) + 113 * (E1 : ℤ) : ℤ)) : ZMod 12769) = ((e * β : ℤ) : ZMod 12769) := by
    rw [hEs]; exact hEe
  have hAP := hAI; push_cast at hAP
  have hEP := hEI; push_cast at hEP
  have hA113 := c2_down hAI; push_cast at hA113
  have hE113 := c2_down hEI; push_cast at hE113
  have hbP := hbI; push_cast at hbP
  have hb113 := c2_down hbI; push_cast at hb113
  have hMP := c2_up hMe; push_cast at hMP
  have hza0 : ((a0 : ℕ) : ZMod 113) = a * β := by linear_combination hA113 - (a1 : ZMod 113) * h113
  have hE0' : ((E0 : ℕ) : ZMod 113) = e * β := by linear_combination hE113 - (E1 : ZMod 113) * h113
  have h1P := congrArg (Int.cast : ℤ → ZMod 12769) h1
  have h2P := congrArg (Int.cast : ℤ → ZMod 12769) h2
  have h1Q := congrArg (Int.cast : ℤ → ZMod 113) h1
  have h2Q := congrArg (Int.cast : ℤ → ZMod 113) h2
  push_cast at h1P h2P h1Q h2Q
  have k := allBelow_spec c2_chkB_ok a0 ha0
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at k
  rcases k with k | k
  · refine k (c2_res0 ?_)
    simp only [q1]; push_cast
    linear_combination c2_q1_sc hza0 hb113.symm - (β : ZMod 113) * β * h1Q -
      (β : ZMod 113) * β * M * M * h113
  have k := allBelow_spec k a1 ha1
  have k := allBelow_spec k Mn hMn
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at k
  rcases k with k | k
  · refine k (c2_res0 ?_)
    simp only [q1]; push_cast
    linear_combination -(c2_sq113 hMP) - c2_q1_sc hAP hbP.symm + (β : ZMod 12769) * β * h1P
  have k := allBelow_spec k E0 hE0
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at k
  rcases k with k | k
  · refine k (c2_res0 ?_)
    simp only [q2]; push_cast
    linear_combination -(c2_sq_sc hE0') - c2_q2_sc hA113 hb113.symm + (β : ZMod 113) * β * h2Q
  have k := allBelow_spec k E1 hE1
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at k
  rcases k with k | k
  · refine k (c2_res0 ?_)
    simp only [q2]; push_cast
    linear_combination -(c2_sq_sc hEP) - c2_q2_sc hAP hbP.symm + (β : ZMod 12769) * β * h2P
  rw [c2_tupB_false hκ hg (A' := (a0 : ℤ) + 113 * (a1 : ℤ)) (Mn := (Mn : ℤ)) (E := (E0 : ℤ) + 113 * (E1 : ℤ))
    (a := a) (b := b) (M := M) (e := e) (β := β) (by rw [hAI]; push_cast; ring)
    (by push_cast; linear_combination hMP) (by rw [hEI]; push_cast; ring) hbP hT hS hre him] at k
  exact Bool.false_ne_true k

/-! ## Identities `T·S = c·R²` on the curve (for the class lemma) and degenerate cases `T = 0` -/

theorem c2_idA {a b M : ℤ} (h1 : -1 * M * M = q1 1 1 a b) :
    (M + a + b) * (-M + a + b) = 2 * (a * a) := by
  simp only [q1] at h1; linear_combination h1

theorem c2_idGA {a b M e : ℤ} (h1 : -1 * M * M = q1 1 1 a b) (h2 : -113 * e * e = q2 1 1 a b) :
    (3 * M + 13 * a + 5 * b) * (4 * M + 113 * e - 5 * a + 13 * b) -
        (4 * M - 113 * e - 5 * a + 13 * b) * (-3 * M - 13 * a - 5 * b) =
      (9 * M + 4 * a + 3 * b) * (9 * M + 4 * a + 3 * b) - (4 * M - 3 * a + 4 * b) * (4 * M - 3 * a + 4 * b) +
        2 * (9 * M + 4 * a + 3 * b) * (4 * M - 3 * a + 4 * b) ∧
    (3 * M + 13 * a + 5 * b) * (-3 * M - 13 * a - 5 * b) +
        (4 * M - 113 * e - 5 * a + 13 * b) * (4 * M + 113 * e - 5 * a + 13 * b) =
      2 * (9 * M + 4 * a + 3 * b) * (4 * M - 3 * a + 4 * b) -
        (9 * M + 4 * a + 3 * b) * (9 * M + 4 * a + 3 * b) + (4 * M - 3 * a + 4 * b) * (4 * M - 3 * a + 4 * b) := by
  simp only [q1, q2] at h1 h2
  exact ⟨by linear_combination 113 * h1, by linear_combination 113 * h2⟩

theorem c2_idB {a b M : ℤ} (h1 : -113 * M * M = q1 1 1 a b) :
    (113 * M + 7 * a + 11 * b) * (-113 * M + 7 * a + 11 * b) = 2 * ((-9 * a + 2 * b) * (-9 * a + 2 * b)) := by
  simp only [q1] at h1; linear_combination 113 * h1

theorem c2_idGB {a b M e : ℤ} (h1 : -113 * M * M = q1 1 1 a b) (h2 : -1 * e * e = q2 1 1 a b) :
    (3 * e - 13 * a + 5 * b) * (-3 * e + 13 * a - 5 * b) -
        (-113 * M - 4 * e - 5 * a - 13 * b) * (-113 * M + 4 * e + 13 * b + 5 * a) =
      (-4 * e - 3 * a - 4 * b) * (-4 * e - 3 * a - 4 * b) - (-9 * e - 3 * b + 4 * a) * (-9 * e - 3 * b + 4 * a) +
        2 * (-4 * e - 3 * a - 4 * b) * (-9 * e - 3 * b + 4 * a) ∧
    (3 * e - 13 * a + 5 * b) * (-113 * M + 4 * e + 13 * b + 5 * a) +
        (-113 * M - 4 * e - 5 * a - 13 * b) * (-3 * e + 13 * a - 5 * b) =
      2 * (-4 * e - 3 * a - 4 * b) * (-9 * e - 3 * b + 4 * a) -
        (-4 * e - 3 * a - 4 * b) * (-4 * e - 3 * a - 4 * b) + (-9 * e - 3 * b + 4 * a) * (-9 * e - 3 * b + 4 * a) := by
  simp only [q1, q2] at h1 h2
  exact ⟨by linear_combination 113 * h1, by linear_combination 113 * h2⟩

theorem c2_pq {p q : ℤ} (h1 : p * p - q * q + 2 * p * q = 0) (h2 : 2 * p * q - p * p + q * q = 0) :
    p = 0 ∧ q = 0 := by
  have h4 : 4 * (p * q) = 0 := by linear_combination h1 + h2
  have hpq : p * q = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have hpp : p * p - q * q = 0 := by linear_combination h1 - 2 * hpq
  rcases mul_eq_zero.mp hpq with hp | hq
  · subst hp; exact ⟨rfl, mul_self_eq_zero.mp (by linear_combination -hpp)⟩
  · subst hq; exact ⟨mul_self_eq_zero.mp (by linear_combination hpp), rfl⟩

theorem c2_degA_T {a b M e : ℤ} (hab : IsCoprime a b) (h1 : -1 * M * M = q1 1 1 a b)
    (h2 : -113 * e * e = q2 1 1 a b) (hT : M + a + b = 0) : False := by
  simp only [q1, q2] at h1 h2
  have ha : a * a = 0 := by
    have : 2 * (a * a) = 0 := by linear_combination (-1) * h1 - (M - a - b) * hT
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have ha0 : a = 0 := mul_self_eq_zero.mp ha
  subst ha0
  apply not_both_dvd (p := 113) (by norm_num) hab
  refine ⟨by simp, ?_⟩
  have hb : (113 : ℤ) ∣ b * b := ⟨e * e, by linear_combination h2⟩
  exact_mod_cast (c2_prime113.dvd_mul.mp hb).elim id id

theorem c2_degA_G {a b M e : ℤ} (hab : IsCoprime a b) (h1 : -1 * M * M = q1 1 1 a b)
    (h2 : -113 * e * e = q2 1 1 a b) (hre : 3 * M + 13 * a + 5 * b = 0)
    (him : 4 * M - 113 * e - 5 * a + 13 * b = 0) : False := by
  simp only [q1, q2] at h1 h2
  obtain ⟨hp, hq⟩ := c2_pq (p := 9 * M + 4 * a + 3 * b) (q := 4 * M - 3 * a + 4 * b)
    (by linear_combination (4 * M + 113 * e - 5 * a + 13 * b) * hre -
      (-3 * M - 13 * a - 5 * b) * him - 113 * h1)
    (by linear_combination (-3 * M - 13 * a - 5 * b) * hre +
      (4 * M + 113 * e - 5 * a + 13 * b) * him - 113 * h2)
  have : a = 0 ∧ b = 0 := by omega
  obtain ⟨rfl, rfl⟩ := this
  exact not_isUnit_zero (isCoprime_zero_left.mp hab)

theorem c2_degB_T {a b M e : ℤ} (hab : IsCoprime a b) (h1 : -113 * M * M = q1 1 1 a b)
    (h2 : -1 * e * e = q2 1 1 a b) (hT : 113 * M + 7 * a + 11 * b = 0) : False := by
  simp only [q1, q2] at h1 h2
  have hR : 2 * ((-9 * a + 2 * b) * (-9 * a + 2 * b)) = 0 := by
    linear_combination (-113 * M + 7 * a + 11 * b) * hT - 113 * h1
  have hR0 : -9 * a + 2 * b = 0 :=
    mul_self_eq_zero.mp ((mul_eq_zero.mp hR).resolve_left (by norm_num))
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  obtain rfl : b = 9 * k := by omega
  have hk : IsUnit k := hab.isUnit_of_dvd' (dvd_mul_left k 2) (dvd_mul_left k 9)
  have he : e * e = 41 := by
    rcases Int.isUnit_iff.mp hk with rfl | rfl <;> linear_combination -h2
  have h6 : e ≤ 6 := by nlinarith
  have h6' : -6 ≤ e := by nlinarith
  interval_cases e <;> omega

theorem c2_degB_G {a b M e : ℤ} (hab : IsCoprime a b) (h1 : -113 * M * M = q1 1 1 a b)
    (h2 : -1 * e * e = q2 1 1 a b) (hre : 3 * e - 13 * a + 5 * b = 0)
    (him : -113 * M - 4 * e - 5 * a - 13 * b = 0) : False := by
  simp only [q1, q2] at h1 h2
  obtain ⟨hp, hq⟩ := c2_pq (p := -4 * e - 3 * a - 4 * b) (q := -9 * e - 3 * b + 4 * a)
    (by linear_combination (-3 * e + 13 * a - 5 * b) * hre -
      (-113 * M + 4 * e + 13 * b + 5 * a) * him - 113 * h1)
    (by linear_combination (-113 * M + 4 * e + 13 * b + 5 * a) * hre +
      (-3 * e + 13 * a - 5 * b) * him - 113 * h2)
  have : a = 0 ∧ b = 0 := by omega
  obtain ⟨rfl, rfl⟩ := this
  exact not_isUnit_zero (isCoprime_zero_left.mp hab)

/-! ## The cases `(G, t)` of `reduce` for `d = 2`, `(r, s) = (1, 1)`, `m = 113` -/

theorem c2_q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem c2_q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring
"""

reduce_thm = r"""
theorem c2_reduce {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (113 * 113) * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 1 1 a b ∧ -113 * e * e = q2 1 1 a b) ∨
       (-1 * M * M = 113 * q1 1 1 a b ∧ -113 * e * e = 113 * q2 1 1 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 1) (s := 1) (m := 113) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 113) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 4)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 113 = {1, 113} from by decide +kernel] at hGd
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
"""

final = r"""

/-! ## The class `d = 2`, with the square classes as named hypotheses -/

/-- Class lemma over `ℤ`, case A (from `T_A·S_A = 2·a²`, `c2_idA`). -/
def c2_HypA : Prop := ∀ a b M e : ℤ, IsCoprime a b → IsCoprime M e →
  -1 * M * M = q1 1 1 a b → -113 * e * e = q2 1 1 a b → M + a + b ≠ 0 →
  ∃ κ u v : ℤ, κ ∈ c2_KL ∧ M + a + b = κ * u * u ∧ -M + a + b = c2_red (2 * κ) * v * v

/-- Class lemma over `ℤ[i]`, case A (from `T_G·S_G = (1 - i)·R_G²`, `c2_idGA`); `γ = x + iy`. -/
def c2_HypGA : Prop := ∀ a b M e : ℤ, IsCoprime a b → IsCoprime M e →
  -1 * M * M = q1 1 1 a b → -113 * e * e = q2 1 1 a b →
  ¬(3 * M + 13 * a + 5 * b = 0 ∧ 4 * M - 113 * e - 5 * a + 13 * b = 0) →
  ∃ g ∈ c2_KG, ∃ x y : ℤ, 3 * M + 13 * a + 5 * b = g.1 * (x * x - y * y) - g.2 * (2 * x * y) ∧
    4 * M - 113 * e - 5 * a + 13 * b = g.1 * (2 * x * y) + g.2 * (x * x - y * y)

/-- Class lemma over `ℤ`, case B (`M = 113M'`, `c2_idB`). -/
def c2_HypB : Prop := ∀ a b M e : ℤ, IsCoprime a b → IsCoprime M e →
  -113 * M * M = q1 1 1 a b → -1 * e * e = q2 1 1 a b → 113 * M + 7 * a + 11 * b ≠ 0 →
  ∃ κ u v : ℤ, κ ∈ c2_KL ∧ 113 * M + 7 * a + 11 * b = κ * u * u ∧
    -113 * M + 7 * a + 11 * b = c2_red (2 * κ) * v * v

/-- Class lemma over `ℤ[i]`, case B (`c2_idGB`). -/
def c2_HypGB : Prop := ∀ a b M e : ℤ, IsCoprime a b → IsCoprime M e →
  -113 * M * M = q1 1 1 a b → -1 * e * e = q2 1 1 a b →
  ¬(3 * e - 13 * a + 5 * b = 0 ∧ -113 * M - 4 * e - 5 * a - 13 * b = 0) →
  ∃ g ∈ c2_KG, ∃ x y : ℤ, 3 * e - 13 * a + 5 * b = g.1 * (x * x - y * y) - g.2 * (2 * x * y) ∧
    -113 * M - 4 * e - 5 * a - 13 * b = g.1 * (2 * x * y) + g.2 * (x * x - y * y)

/-- The class `d = 2` has no points: the type of `Class2` in `Class113.lean`. -/
theorem c2_class2 (hA : c2_HypA) (hGA : c2_HypGA) (hB : c2_HypB) (hGB : c2_HypGB) :
    ∀ M e N : Int, IsCoprime M e →
      N * N = 2 * (M * M * (M * M)) + 2 * (113 * 113) * (e * e * (e * e)) → False := by
  intro M e N hMe hN
  obtain ⟨a, b, hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := c2_reduce hMe hN
  · by_cases hT0 : M + a + b = 0
    · exact c2_degA_T hab h1 h2 hT0
    by_cases hG0 : 3 * M + 13 * a + 5 * b = 0 ∧ 4 * M - 113 * e - 5 * a + 13 * b = 0
    · exact c2_degA_G hab h1 h2 hG0.1 hG0.2
    obtain ⟨κ, u, v, hκ, hT, hS⟩ := hA a b M e hab hMe h1 h2 hT0
    obtain ⟨g, hg, x, y, hre, him⟩ := hGA a b M e hab hMe h1 h2 hG0
    exact c2_caseA hab h1 h2 hκ hT hS hg hre him
  · have hM : (113 : ℤ) ∣ M := by
      have : (113 : ℤ) ∣ M * M := ⟨-q1 1 1 a b, by linear_combination -h1⟩
      exact (c2_prime113.dvd_mul.mp this).elim id id
    obtain ⟨M', rfl⟩ := hM
    have h1' : -113 * M' * M' = q1 1 1 a b :=
      mul_left_cancel₀ (show (113 : ℤ) ≠ 0 by norm_num) (by linear_combination h1)
    have h2' : -1 * e * e = q2 1 1 a b :=
      mul_left_cancel₀ (show (113 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)
    have hMe' : IsCoprime M' e := hMe.of_mul_left_right
    by_cases hT0 : 113 * M' + 7 * a + 11 * b = 0
    · exact c2_degB_T hab h1' h2' hT0
    by_cases hG0 : 3 * e - 13 * a + 5 * b = 0 ∧ -113 * M' - 4 * e - 5 * a - 13 * b = 0
    · exact c2_degB_G hab h1' h2' hG0.1 hG0.2
    obtain ⟨κ, u, v, hκ, hT, hS⟩ := hB a b M' e hab hMe' h1' h2' hT0
    obtain ⟨g, hg, x, y, hre, him⟩ := hGB a b M' e hab hMe' h1' h2' hG0
    exact c2_caseB hab h1' h2' hκ hT hS hg hre him

#print axioms c2_class2

end CongruentNumberCurves.RankV2.Class113
"""

head = r"""import CongruentNumberCurves.RankV2.SecondDescent
import CongruentNumberCurves.RankV2.ExactRankShift
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Class `d = 2` of `E′ : Y² = X³ + 4·113²X` (written by `gen_class2.py`)

`N² = 2M⁴ + 2·113²e⁴`. `reduce` with `(r, s) = (1, 1)`, `m = 113` leaves `(G, t) = (1, -1)` (case A) and
`(113, -1)` (case B, `M = 113M'`); the others die modulo `2^k` or turn into these under `(a, b) ↦ (b, -a)`.

In each case the pencils give `T_A·S_A = 2·R_A²` over `ℤ` and `T_G·S_G = (1 - i)·R_G²` over `ℤ[i]`. Given the square
classes (`T_A = κ·u²`, `S_A = red(2κ)·v²`, `T_G = g·γ²`, hypotheses `c2_HypA` … `c2_HypGB`), everything is read
modulo `113²` with `i ↦ ±j`: scaling by `β = b⁻¹` puts `b = 1`, and for every residue tuple the six pairwise products
of `T_A, S_A, T_G(j), T_G(-j)` are in no allowed pattern (`c2_chkA_ok`, `c2_chkB_ok`, by `decide +kernel`).
The degenerate cases `T = 0` are done by hand.
-/

namespace CongruentNumberCurves.RankV2.Class113

open CongruentNumberCurves.RankV2.SecondDescent
"""

text = head + data + static.replace("@KDEC@", KDEC) + "".join(dead) + reduce_thm + "\n".join(uses) + final
open(OUT, "w", encoding="utf-8", newline="\n").write(text)
print("escrito", OUT, len(text.splitlines()), "lineas;", len(dead), "casos muertos")
