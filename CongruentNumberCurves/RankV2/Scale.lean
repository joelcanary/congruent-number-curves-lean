/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.Defs
public import CongruentNumberCurves.RankV2.Assemble
public import RankCertificates.Normalization

/-! # From `E_m` to `E_n` with `n = m k²`

The curves `y² = x³ − n² x` and `y² = x³ − m² x` are isomorphic over `ℚ` when `n = m k²`
(the change `x ↦ k² x`, `y ↦ k³ y`), so an exact rank for `E_m` is one for `E_n`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2

open RankCertificates RankCertificates.Normalization WeierstrassCurve

/-- An exact rank for `E_m` gives the rank of the curve `E n` of the problem for `n = m k²`. -/
theorem rank_E_eq_of_scale {n : ℚ} (m k : ℕ) (hm : m ≠ 0) (hk : k ≠ 0)
    (hn : n = (m : ℚ) * (k : ℚ) ^ 2) {r : ℕ}
    (h : HasExactRank (twoTorsionModel 0 (-(m : ℚ) ^ 2)) r) :
    Module.rank ℤ (E n).Point = r := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  haveI : (model 0 (-(m : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by simpa using hm0) (by
      have : (0 : ℚ) ^ 2 - 4 * -(m : ℚ) ^ 2 = 4 * (m : ℚ) ^ 2 := by ring
      rw [this]
      positivity)
  have hW : (E n : WeierstrassCurve ℚ) = model ((k : ℚ) ^ 2 * 0) ((k : ℚ) ^ 4 * (-(m : ℚ) ^ 2)) := by
    rw [hn]
    ext <;> simp [model] <;> ring
  have h2 : HasExactRank (model 0 (-(m : ℚ) ^ 2)) r := h
  have h3 := (hasExactRank_iff_of_addEquiv (modelCoordinateScaleEquiv (k : ℚ) 0 (-(m : ℚ) ^ 2) hk0) r).mpr h2
  unfold HasExactRank rationalRank at h3
  rw [← hW] at h3
  exact h3

end CongruentNumberCurves.RankV2
