/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.HardPrimes.P337.Rank
public import CongruentNumberCurves.RankV2.HardPrimes.P409.Rank
public import CongruentNumberCurves.RankV2.HardPrimes.P521.Rank
public import CongruentNumberCurves.RankV2.HardPrimes.P569.Rank
public import CongruentNumberCurves.RankV2.HardPrimes.P577.Rank
public import CongruentNumberCurves.RankV2.HardPrimes.P593.Rank

/-! # Six primes `p ≡ 1 (mod 8)` from 337 to 593: rank 0, not congruent (version 7)

For `p = 337, 409, 521, 569, 577, 593`, as for 113, the second descent over `ℚ` of version 4 does not decide the rank
of `E_p`. The 2-isogeny descent leaves the classes `2`, `p` and `2p` on `E' : y² = x³ + 4p²x`, and each is excluded
by showing that its quartic `N² = d·M⁴ + d·m²·e⁴` has no solution with `M, e` coprime:

* `d = p` (`P…/ClassDp.lean`, on `CheckDp`) and `d = 2p` (`P…/ClassD2p.lean`, on `CheckD2p`): rational and Gaussian
  cones, square classes over `ℤ` and `ℤ[i]`, and checks modulo 32 and 64 by the kernel;
* `d = 2` (`P…/ClassD2.lean`, on `CheckD2`): a rational and a Gaussian tangent cone in each of the two cases, and a
  check modulo `p²` that walks the `p + 1` points of the line modulo `p`, lifts them with a table of square roots and
  inverses modulo `p` (Hensel's lemma), and compares the codes of six coordinates with the patterns the square classes
  allow. For 569 the Gaussian cone needs the third prime 13 (`P569/ClassLemmaQ.lean`).

On `E` the image is the 2-torsion, so `E_p(ℚ)` has rank 0 and `p` is not a congruent number. Neither the conjecture of
Birch and Swinnerton-Dyer nor Tunnell's theorem is used.
-/

@[expose] public section

namespace CongruentNumberCurves

/-- The six primes `p ≡ 1 (mod 8)` from 337 to 593 that are decided here. -/
def hardPrimes : List ℕ := [337, 409, 521, 569, 577, 593]

/-- **The rank of `E_p(ℚ)` is 0** for `p = 337, 409, 521, 569, 577, 593`. -/
theorem rank_E_hardPrimes {p : ℕ} (hp : p ∈ hardPrimes) : Module.rank ℤ (E (p : ℚ)).Point = 0 := by
  simp only [hardPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact_mod_cast rank_E337
  · exact_mod_cast rank_E409
  · exact_mod_cast rank_E521
  · exact_mod_cast rank_E569
  · exact_mod_cast rank_E577
  · exact_mod_cast rank_E593

/-- **337, 409, 521, 569, 577 and 593 are not congruent numbers.** -/
theorem not_congruentNumber_hardPrimes {p : ℕ} (hp : p ∈ hardPrimes) : ¬congruentNumber p := by
  simp only [hardPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_congruentNumber_337
  · exact not_congruentNumber_409
  · exact not_congruentNumber_521
  · exact not_congruentNumber_569
  · exact not_congruentNumber_577
  · exact not_congruentNumber_593

end CongruentNumberCurves
