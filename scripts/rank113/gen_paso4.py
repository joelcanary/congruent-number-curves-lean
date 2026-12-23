import sys, os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import gen_second_descent as gsd
n, d, r, s, m = 113, 113, 7, 8, 2
LIVE = {(1, 1), (1, -1), (1, 113), (1, -113), (2, 2), (2, -2), (2, 226), (2, -226)}
texts, uses = [], []
for G in (1, 2):
    for t0 in (1, 2, 113, 226):
        for t in (t0, -t0):
            if (G, t) in LIVE:
                tt = t // G
                br = "Or.inl" if abs(tt) == 1 else "Or.inr"
                nz = f"(show ({G} : ℤ) ≠ 0 by norm_num)"
                if t < 0:
                    uses.append(f"  · exact ⟨a, b, hab, {br} ⟨mul_left_cancel₀ {nz} (by linear_combination h1),\n"
                                f"      mul_left_cancel₀ {nz} (by linear_combination h2)⟩⟩")
                else:
                    uses.append(f"  · exact ⟨b, -a, hab.symm.neg_right, {br} ⟨mul_left_cancel₀ {nz}\n"
                                f"      (by rw [p4_q1_rot]; linear_combination -h1),\n"
                                f"      mul_left_cancel₀ {nz} (by rw [p4_q2_rot]; linear_combination -h2)⟩⟩")
            else:
                name, p, text = gsd.case(n, d, r, s, m, G, t)
                texts.append(text.replace("theorem case_", "theorem p4_case_"))
                uses.append(f"  · exact (p4_case_{name[5:]} a b M e (not_both_dvd (p := {p}) (by norm_num) hab)\n"
                            f"      (not_both_dvd (p := {p}) (by norm_num) hMe) (by linear_combination h1)\n"
                            f"      (by linear_combination h2)).elim")
head = """import CongruentNumberCurves.RankV2.SecondDescent
import CongruentNumberCurves.RankV2.ExactRankShift

/-!
# Class `d = 113`, step 4

`reduce` with `(r, s) = (7, 8)` and `m = 2` gives 16 cases `(G, t)`, `G ∣ 2`, `t ∣ 226`. Twelve have no points
modulo 4 (`no_points_normalized`, cases written by `gen_paso4.py` with `gen_second_descent.py`). In the other
eight, `G = 2` divides out and `t > 0` becomes `-t` under `(a, b) ↦ (b, -a)`, leaving `t ∈ {-1, -113}`.
-/

namespace CongruentNumberCurves.RankV2.Class113

open CongruentNumberCurves.RankV2.SecondDescent

theorem p4_q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem p4_q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring
"""
thm = """
theorem reduce113 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 113 * (M * M * (M * M)) + 452 * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 7 8 a b ∧ 2 * -1 * e * e = q2 7 8 a b) ∨
       (-113 * M * M = q1 7 8 a b ∧ 2 * -113 * e * e = q2 7 8 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 7) (s := 8) (m := 2) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 2) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 226)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 2 = {1, 2} from by decide +kernel] at hGd
  rw [show Nat.divisors 226 = {1, 2, 113, 226} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
"""
out = head + "".join(texts) + thm + "\n".join(uses) + "\n\n#print axioms reduce113\n\nend CongruentNumberCurves.RankV2.Class113\n"
open("Paso4.lean.in", "w", encoding="utf-8", newline="\n").write(out)
print(len(texts), "casos muertos,", len(uses), "ramas")
