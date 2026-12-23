/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent

/-!
# The cases `G = p` of the second descent, modulo `p` instead of `p²`

In a case `t·M² = p·q1(a, b)`, `(t·p)·e² = p·q2(a, b)` of `SecondDescent.lean` with `t = ±1` and `p` prime, `p`
divides `M`. Writing `M = p·M′` and dividing both equations by `p` gives the case
`(t·p)·M′² = q1(a, b)`, `t·e² = q2(a, b)` with `G = 1`, and `M′, e` are not both divisible by `p` (since `e` is not).
A check modulo `p` of that case (`no_points_normalized` with `k = 1`) excludes the original one. This is the same
information as the check modulo `p²` of version 4, with masks of `p` bits instead of `p²`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.SecondDescent

/-- **A case with `G = p`, checked modulo `p`.** -/
theorem no_points_div {p : Nat} {r s t : Int} {AU AZ BA BU : Nat}
    (hp : p.Prime) (ht : t * t = 1)
    (hm : masksOk (p ^ 1) p (t * p) t AU AZ BA BU = true)
    (hc : checkNormalized (p ^ 1) p r s 1 AU AZ BA BU = true)
    (a b M e : Int) (hab : ¬((p : Int) ∣ a ∧ (p : Int) ∣ b))
    (hMe : ¬((p : Int) ∣ M ∧ (p : Int) ∣ e))
    (h1 : t * (M * M) = p * q1 r s a b) (h2 : (t * p) * (e * e) = p * q2 r s a b) : False := by
  have hpi : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : Int) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hM : (p : Int) ∣ M := by
    have hd : (p : Int) ∣ t * (M * M) := ⟨_, h1⟩
    rcases hpi.dvd_or_dvd hd with h | h
    · exfalso
      apply hpi.not_dvd_one
      have h' := dvd_mul_of_dvd_left h t
      rwa [ht] at h'
    · rcases hpi.dvd_or_dvd h with h | h <;> exact h
  obtain ⟨M', rfl⟩ := hM
  apply no_points_normalized (p := p) (k := 1) (G := 1) (c1 := t * p) (c3 := t) hp one_pos hm hc a b M' e hab
  · rintro ⟨_, he⟩
    exact hMe ⟨dvd_mul_right _ _, he⟩
  · have h0 : (p : Int) * ((t * p) * (M' * M') - 1 * q1 r s a b) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hp0
    · linear_combination h
  · have h0 : (p : Int) * (t * (e * e) - 1 * q2 r s a b) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hp0
    · linear_combination h

end CongruentNumberCurves.RankV2.SecondDescent
