# Exact ranks of congruent number curves: all n ≤ 113, all primes below 337 and six primes up to 593, without BSD

Lean 4 proofs, with Mathlib, about the curves `E_n : y² = x³ − n²x` over `ℚ`. A natural number `n` is *congruent* if
it is the area of a right triangle with rational sides.

| Result | Lean name | File |
|---|---|---|
| For every rational `n ≠ 0`, a point of `E_n(ℚ)` has finite order iff `2P = 0` | `CongruentNumberCurves.isOfFinAddOrder_iff` | `CongruentNumberCurves/Basic.lean` |
| The points of finite order are `O`, `(0, 0)`, `(n, 0)`, `(−n, 0)` | `CongruentNumberCurves.isOfFinAddOrder_some_iff` | `CongruentNumberCurves/Basic.lean` |
| For every natural `n ≠ 0`: `n` is congruent ⟺ `E_n(ℚ)` has positive rank | `CongruentNumberCurves.congruentNumber_iff_rank` | `CongruentNumberCurves/Basic.lean` |
| `rank E_n(ℚ) ≥ 2` for 229 values of `n ≤ 3000` | `CongruentNumberCurves.two_le_rank_E<n>` | `CongruentNumberCurves/Rank2Upto*.lean` |
| `rank E_n(ℚ) ≥ 3` for `n = 1254, 2605, 2774` | `CongruentNumberCurves.three_le_rank_E<n>` | `CongruentNumberCurves/Rank3.lean` |
| `rank E_n(ℚ) = 2` (`= 3` for `n = 1254, 2605, 2774`) for all 229 of those values | `CongruentNumberCurves.rank_E<n>` | `CongruentNumberCurves/RankV2/ExactRankE.lean`, `ExactRankSha.lean`, `ExactRank2379.lean` |
| The rank of `E_n(ℚ)` for every `0 < n < 100` | `CongruentNumberCurves.rank_E_below100` | `CongruentNumberCurves/RankV2/RankBelow100.lean` |
| For `0 < n < 100`: `n` is congruent ⟺ `n` is one of the 50 numbers `5, 6, 7, 13, …, 95, 96` | `CongruentNumberCurves.congruentNumber_below100` | `CongruentNumberCurves/RankV2/RankBelow100.lean` |
| `rank E_113(ℚ) = 0` | `CongruentNumberCurves.rank_E113` | `CongruentNumberCurves/RankV2/Rank113.lean` |
| `113` is not a congruent number | `CongruentNumberCurves.not_congruentNumber_113` | `CongruentNumberCurves/RankV2/Rank113.lean` |
| The rank of `E_n(ℚ)` for every `0 < n ≤ 113` | `CongruentNumberCurves.rank_E_le113` | `CongruentNumberCurves/RankV2/RankLe113.lean` |
| For `0 < n ≤ 113`: `n` is congruent ⟺ `n` is one of the 57 numbers `5, 6, 7, 13, …, 111, 112` | `CongruentNumberCurves.congruentNumber_le113` | `CongruentNumberCurves/RankV2/RankLe113.lean` |
| The rank of `E_p(ℚ)` for every prime `p < 337` | `CongruentNumberCurves.rank_E_prime_below337` | `CongruentNumberCurves/RankV2/PrimesBelow337.lean` |
| For a prime `p < 337`: `p` is congruent ⟺ `p ≡ 5, 7 (mod 8)` or `p ∈ {41, 137, 257, 313}` | `CongruentNumberCurves.congruentNumber_prime_below337` | `CongruentNumberCurves/RankV2/PrimesBelow337.lean` |
| `rank E_p(ℚ) = 0` for `p = 337, 409, 521, 569, 577, 593` | `CongruentNumberCurves.rank_E_hardPrimes` | `CongruentNumberCurves/RankV2/HardPrimes.lean` |
| These six primes are not congruent numbers | `CongruentNumberCurves.not_congruentNumber_hardPrimes` | `CongruentNumberCurves/RankV2/HardPrimes.lean` |

In all, 474 theorems: the three general results, 232 lower bounds (229 of rank ≥ 2 and 3 of rank ≥ 3) for 229
distinct values of `n`, 229 exact ranks, the two theorems of version 4 for `n < 100`, the two of version 5 for
`n = 113`, the four of version 6 for `n ≤ 113` and for the primes below 337, and the two of version 7 for six primes
from 337 to 593. The three values of rank 3 are among the 229.

These 229 values of `n` are **all** the `n ≤ 3000` whose curve has rank at least 2 in the
[LMFDB](https://www.lmfdb.org/) congruent-number data (computed by R. Rathbun), and the points are the generators listed
there. So, for each of them, the Lean lower bound reaches the rank recorded in the LMFDB. Versions 2 and 3 add the
matching upper bound for all of them, so that the rank is proved to be exactly the one in the LMFDB.

The statements, with the two definitions they use, are in [`Challenge.lean`](Challenge.lean); [`Solution.lean`](Solution.lean)
imports the proofs. No `sorry`, no `native_decide`; every result depends only on `propext`, `Classical.choice` and
`Quot.sound`.

Version 1 (the lower bounds) is registered in Palomar as
[PALOMAR-2026-12-04-000045](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000045) (commit `515852d`,
Lean and Mathlib 4.35.0). Version 2 (commit `b60153c`) adds the exact ranks for 226 of the 229 values; version 3
(commit `7a8a572`) adds the last three, `n = 1513`, `2329` and `2379`. Version 4 (commit `a6ef91e`) decides every `n < 100`: the rank of
`E_n(ℚ)` is proved for each of them, and so the congruent numbers below 100 are exactly the 50 listed in
`congruentBelow100`. No conjecture is assumed: neither the Birch and Swinnerton-Dyer conjecture nor Tunnell's
theorem (which needs it for the converse).

Version 5 (commit `1df51cb`) proves that `E_113(ℚ)` has rank 0, so that 113 is not a congruent number. For this prime the
second descent of versions 3 and 4 is not enough; it is completed with a second condition over the Gaussian integers
(see below).

Version 6 (commit `9e1caaf`) decides every `n ≤ 113` and every prime below 337. The rank of `E_n(ℚ)` is proved for each `0 < n ≤ 113`, so
the congruent numbers up to 113 are exactly the 57 of `congruentLe113` (the 50 below 100 and 101, 102, 103, 109, 110,
111, 112). The rank of `E_p(ℚ)` is proved for each of the 67 primes `p < 337`, so a prime `p < 337` is congruent
exactly when `p ≡ 5, 7 (mod 8)` or `p` is one of 41, 137, 257, 313. Again no conjecture is assumed. Among these primes, the nine `p ≡ 1 (mod 8)` that are not congruent are 17, 73, 89, 97, 113, 193, 233,
241 and 281; 337 is the next prime for which the second descent over `ℚ` of version 4 is not enough, as for 113.

Version 7 (commit `da41c71`), registered in Palomar on 25 December 2026 as
[version 7 of the same entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000045&version=7), proves that `E_p(ℚ)` has rank 0, so that `p` is not a congruent number, for the six primes `p ≡ 1 (mod 8)`
of `hardPrimes`: 337, 409, 521, 569, 577 and 593. For each of them the method of version 5 for 113 is made to work
for any prime (see below). Again no conjecture is assumed. The LMFDB records rank 0 for all six in `CN.rank`.

## What is not proved

* **Completeness of the list.** That the 229 values are *all* the `n ≤ 3000` with rank at least 2 comes from the LMFDB,
  not from this repository.
* Nothing about the Birch and Swinnerton-Dyer conjecture or Tunnell's theorem. The list of congruent numbers up to
  113 and the list of congruent primes below 337 are proved without them, curve by curve.
* No classification of the primes from 337 on. Some larger primes are among the 229 values above, so their rank is
  proved (for example `353`, of rank 2), and version 7 proves rank 0 for 337, 409, 521, 569, 577 and 593, but nothing
  is proved about the others (for example 401, 433 and 449, of rank 0 in `CN.rank`, are not treated). For primes `p ≢ 1 (mod 8)` the answer is classically known to depend only on
  `p mod 8`, but that general statement is not proved here; each prime below 337 is treated by its own certificate.

## How the proofs go

**Torsion** (2-adic, without reduction modulo primes or Nagell–Lutz). If `s = x / n`, then `x(2P) / n = D(s)` with
`D(s) = (s² + 1)² / (4s(s² − 1))`. The 2-adic valuation of `D(s)` is always negative, and once the valuation of `s` is
negative, doubling lowers it by exactly 2; so for a point with `y ≠ 0`, the points `2P, 4P, 8P, …` are all distinct.

**Criterion.** A right triangle `(a, b, c)` of area `n` gives the point `(c²/4, c(a² − b²)/8)` with `y ≠ 0`, of infinite
order by the torsion result; conversely a point `(x, y)` with `y ≠ 0` gives the triangle
`((x² − n²)/y, 2nx/y, (x² + n²)/y)`.

**Rank.** If `R = 2S`, then `x(R)`, `x(R) − n` and `x(R) + n` are squares. For two points `P₁, P₂`, if none of the
twelve points `εP₁ + ηP₂ + t` (`(ε, η) ≠ (0, 0)`, `t` torsion) passes that test, a short argument in the group shows
that `P₁, P₂` are independent, so the rank is at least 2; three points need twenty-eight combinations. Each "not a
square" is checked by a sign or by a quadratic non-residue modulo a small prime, with `decide` in `ZMod p`.

**Exact rank (version 2).** Descent by the 2-isogeny `E_n → E′_n : y² = x³ + 4n²x` with kernel `(0, 0)`, using the
library of P. M. Aronow: if the images of the two connecting maps (a point goes to its `x`-coordinate modulo squares)
have `2^d` and `2^d′` elements, the rank is `d + d′ − 2`. Each image lies in the classes `±∏ pᵉ` with `p ∣ 2n`, and
inside the kernel of some linear conditions over `F₂`, each proved in Lean from the equation of the curve: the sign,
the parity of a `p`-adic valuation, a quadratic character at `p`, and residues modulo 8 at 2. Explicit points give
classes in the image. A single evaluation by the Lean kernel (`decide +kernel`) per curve checks that the kernel of the
conditions is exactly the span of the classes of the points, which gives the upper and the lower bound at once.
A value `n = m k²` reduces to `m` by the change `x ↦ k²x, y ↦ k³y`; the 226 values come from 146 squarefree `m`. The
finite generation of `E_n(ℚ)` is taken from M. Stoll's formalization of the Mordell–Weil theorem.

**The last three (version 3).** For `n = 1513`, `2329` and `2379` the local conditions above only bound the rank by 4.

* `n = 1513` and `2329` (`ExactRankSha.lean`): no local condition can do better, so a second descent is needed.
  (Outside Lean, PARI's `ellrank` reports nontrivial 2-torsion in the Tate–Shafarevich group of these two curves;
  that is context, not a statement proved here.) On `E′` the conditions leave 8 classes. A point of `E′` with
  `x = d s²` gives a coprime solution of the quartic `N² = d M⁴ + d m² e⁴` (`m = 2n/d`), and for `d = 2, 17, 34`
  there is none (`SecondDescent.lean`): the point `(d M², d m e², N)` of the conic `X² + Y² = d Z²` is parametrized
  from a fixed rational point, a gcd argument leaves finitely many cases, and each case has no solution modulo
  `2²`, `2³`, `2⁴`, `17`, `89`, `137` or `17²`, checked by the kernel. Since the image is a group, it is then exactly
  `{1, 2n}`, and the rank is `3 + 1 − 2 = 2`.
* `n = 2379` (`ExactRank2379.lean`): the translation `x ↦ x − n` gives `y² = x (x − n) (x − 2n)`, and the 2-isogeny
  with kernel `(0, 0)` of that model gives the bound: on one side the image is the 16 positive classes of
  `2, 3, 13, 61` (the negative ones are excluded at the real place, each positive one is the class of a point), on
  the other it is trivial (each of the 15 other classes would give a quartic with no solution modulo 9, 16 or 169).
  So the rank is `4 + 0 − 2 = 2`.

**Every `n < 100` (version 4).** A value `n = m k²` has the rank of `m`, so it is enough to treat the 61 squarefree
`m < 100` (`RankBelow100.lean`, generated by [`scripts/gen_below100_all.py`](scripts/gen_below100_all.py)).

* 51 of them (rank 0 or 1) by the certificate checker of version 2 (`ExactRankBelow100.lean`, `scripts/gen_cert.py`),
  and `34, 41, 65` (rank 2) are already in version 2.
* `42` and `66` (`ExactRankShift.lean`, `scripts/gen_shift.py`): the 2-isogeny with kernel `(0, 0)` of the model
  translated by `x ↦ x + n` gives the bound 0, as for 2379.
* `17, 73, 89, 97` (`ExactRankSD.lean`, `scripts/gen_sd_small.py`): primes `≡ 1 (mod 8)`. On `E′` the local conditions
  leave the classes `2, p, 2p`; each is excluded by the second descent of version 3, with no solution modulo a
  prime power (for `p = 73, 89, 97` modulo `p²`).
* `82` (`ExactRank82.lean`, `scripts/gen_82.py`): neither isogeny through `(0, 0)` nor the one through `(−82, 0)`
  gives the bound alone. (Outside Lean, PARI's `ellrank`, by a 2-descent with the Cassels pairing that does not assume
  any conjecture, gives a 2-part of order 4 in the Tate–Shafarevich group of `E_82`, the same order 4 that the Birch
  and Swinnerton-Dyer conjecture predicts for the whole group; that is context for the descent, not a statement
  proved here.) After `x ↦ x + 82` the curve is
  `y² = x (x + 82) (x + 164)`. On the isogenous curve `y² = x³ − 492 x² + 6724 x` only the class 41 has points
  everywhere locally; its quartic factors over `ℚ` as `41 (M² − 4Me + 2e²)(M² + 4Me + 2e²)` and has no solution
  modulo 41. On the curve itself the classes `−1, −2, 41, 82` have points everywhere locally. The quartic of `−1` is
  `N² = (M² − 82e²)(164e² − M²)`; by the parity of `M` and whether 41 divides it, either a congruence modulo 8 fails
  or the two factors give a point on the quartic of the class 41 or 82 of `y² = x³ + 492 x² + 6724 x`. Those two
  quartics have no rational point: the conic `N² = c (X² − 2Y²)` is parametrized, which writes `M²` and `e²` as
  binary quadratic forms up to a common factor dividing 656, and every such factor fails at the real place or
  modulo 64. The image is a group, so `−2, 41, 82`, which are `−1` times a class of the 2-torsion, are excluded too.

**`n = 113` (version 5).** `113` is a prime `≡ 1 (mod 16)`. On `E′ : y² = x³ + 4·113²x` the local conditions leave
the classes `2, 113, 226`, and each is excluded by showing that its quartic `N² = d M⁴ + d m² e⁴` (`m = 226/d`) has no
solution with `M, e` coprime (`RankV2/Rank113/`, from the scripts in [`scripts/rank113/`](scripts/rank113)).

* `d = 113` (`ClassD113.lean`): the conic `X² + Y² = 113 Z²` is parametrized from `(7, 8)`, and eight of the sixteen
  cases have no solution modulo 4; the other eight reduce to two. In each, the tangent form `T` (linear in the
  variables) is `κ u²` with `κ` one of `±1, ±2, ±113, ±226`, by a descent on `|T|`, and with this condition the cases
  have no solution modulo 32.
* `d = 2` and `d = 226` (`ClassD2.lean`, `ClassD226.lean`): here the parametrization over `ℚ` alone did not give a
  contradiction modulo the prime powers we tried, outside Lean. In each remaining case the quartic gives two
  identities `T·S = c·R²`, one over `ℤ` and one over `ℤ[i]`, with `T, S, R` linear forms and `c` a fixed constant. A
  prime that divides `T`, `S` and `R` divides `226` (`ConeDet.lean`), so `T` and `S` are each a square times a square
  class (`ClassLemma.lean`): `±1, ±2, ±113, ±226` over `ℤ`, and over `ℤ[i]` a unit times a product of distinct
  factors among `1 + i`, `7 + 8i`, `7 − 8i`, where `113 = (7 + 8i)(7 − 8i)`. With both conditions there is no solution
  modulo `113²` for `d = 2` or modulo `64` for `d = 226`; the kernel checks this, for `d = 226` one residue of `a` at a
  time.

So the image on `E′` is trivial, on `E` it is the 2-torsion, and the rank is `2 + 0 − 2 = 0`.

**Every `n ≤ 113` (version 6).** `RankV2/RankLe113.lean` (generated by [`scripts/gen_le113.py`](scripts/gen_le113.py))
adds `100 ≤ n ≤ 112` to version 4 and 5: `n = m k²` with `m` squarefree, and `E_m` has its rank from version 4
(`m = 1, 3, 7, 26` for 100, 108, 112, 104), from the prime certificates below (`m = 101, 103, 107, 109`), or from new
certificates of the checker of version 2 (`m = 102, 105, 106, 110, 111`, `ExactRankBelow114.lean`).

**The primes below 337 (version 6).** `RankV2/PrimesBelow337.lean` (generated by
[`scripts/gen_primes337.py`](scripts/gen_primes337.py)) takes the rank of each `E_p`, `p < 337` prime, from a theorem of
the project, and `interval_cases` with `norm_num` sets the other numbers aside.

* `p < 100`: version 4; `p = 113`: version 5; `p = 137, 257, 313` (rank 2): version 2.
* The 34 other primes between 100 and 337 with `p ≢ 1 (mod 8)` (rank 1 if `p ≡ 5, 7 (mod 8)`, rank 0 if
  `p ≡ 3 (mod 8)`): the certificate checker of version 2 (`ExactRankPrimes.lean`, `scripts/gen_cert.py`).
* `193, 233, 241, 281` (rank 0, `p ≡ 1 (mod 8)`): the second descent used for 17, 73, 89, 97 in version 4
  (`ExactRankSD337.lean`, `scripts/gen_sd_small.py`). The classes `2, p, 2p` on `E′` are excluded case by case,
  modulo a power of 2 or modulo `p`. In version 4 two cases of the class 2 (`G = p`, `t = ±1`) were checked modulo
  `p²`; here `p` divides `M` in those cases, and after dividing by `p` the check is modulo `p`
  (`SecondDescentDiv.lean`), which keeps the kernel check small (`p²` would be up to `281² = 78961`).

**Six primes `p ≡ 1 (mod 8)` from 337 to 593 (version 7).** `RankV2/HardPrimes.lean` collects the theorems of
`RankV2/HardPrimes/P<p>/Rank.lean`, one folder per prime, written by the scripts in
[`scripts/hardprimes/`](scripts/hardprimes) from the data in `scripts/hardprimes/data/`. As for 113, on
`E′ : y² = x³ + 4p²x` the local conditions leave the classes `2, p, 2p`, and each quartic `N² = d M⁴ + d m² e⁴` is
shown to have no solution with `M, e` coprime. The checks no longer depend on the prime: they are proved once, in
`HardPrimes/CheckDp.lean`, `CheckD2p.lean` and `CheckD2.lean`, and each prime only supplies data and a kernel
evaluation.

* `d = p` (`ClassDp.lean`): the conic is parametrized from `p = r² + s²`, the tangent forms have square classes over
  `ℤ` (`ClassLemma.lean`), and the check is modulo 32, with one tangent per case (two in one case of 409).
* `d = 2p` (`ClassD2p.lean`): rational and Gaussian tangents, square classes over `ℤ` and `ℤ[i]`, check modulo 64.
* `d = 2` (`ClassD2.lean`): as for 113, a rational and a Gaussian tangent, and a check modulo `p²`. The check of
  `CheckD2.lean` runs over the `p + 1` points `(a : b)` modulo `p` and the lifts of one coordinate; instead of running
  over the other two variables, it takes them from the two cone equations, up to sign: one modulo `p` from a table of
  square roots and one modulo `p²` by a Hensel step with a table of inverses. Both tables are checked by the kernel.
* For 569 the tangents of the class 2 need the third prime 13 in their determinants, so the square classes are over `{2, 13, 569}`
  over `ℤ` and include the factors `3 ± 2i` of 13 over `ℤ[i]` (`P569/ClassLemmaQ.lean`). For 593 the Gaussian tangents
  of the class 2 come from points of the cone found by a wider search (`scripts/hardprimes/gpn.py`, coordinates up
  to 30); a search with coordinates up to 12 found none.

The same check, run on 113 as a control, proves its class 2 again (outside the repository).

## Sources and related work

* The LMFDB Collaboration, *The L-functions and modular forms database*, congruent number curves
  ([lmfdb.org/EllipticCurve/Q/CongruentNumbers](https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers)), data of
  R. L. Rathbun: the ranks (`CN.rank`) select the values of `n`, and the generators (`CN.MWgroup`) are the points of
  the certificates.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, [doi:10.1007/978-1-4612-0909-6](https://doi.org/10.1007/978-1-4612-0909-6), Chapter I.
* The definition `congruentNumber` is copied from Google DeepMind's
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/CongruentNumber.lean)
  (Apache 2.0).
* The torsion file comes from the same author's
  [congruent-numbers-certified](https://github.com/joelcanary/congruent-numbers-certified), which also certifies in Lean
  a right triangle for each of the 553,177 congruent numbers up to 10⁶.
* The ranks themselves were known long before. G. Kramarz, *All congruent numbers less than 2000*, Math. Ann. 273
  (1986), 337–340, [doi:10.1007/BF01451411](https://doi.org/10.1007/BF01451411); K. Noda and H. Wada, *All congruent
  numbers less than 10000*, Proc. Japan Acad. Ser. A 69 (1993), 175–178,
  [doi:10.3792/pjaa.69.175](https://doi.org/10.3792/pjaa.69.175), who already single out 1254, 2605 and 2774 among the
  `n < 10000` with `n ≡ 5, 6, 7 (mod 8)` where `L′(E_n, 1) = 0`; and F. R. Nemenzo, *All congruent numbers less than
  40000*, Proc. Japan Acad. Ser. A 74 (1998), 29–31, [doi:10.3792/pjaa.74.29](https://doi.org/10.3792/pjaa.74.29),
  who computes the ranks by 2-descent. N. F. Rogers, *Rank computations for the congruent number elliptic curves*,
  Experiment. Math. 9 (2000), 591–594, [doi:10.1080/10586458.2000.10504662](https://doi.org/10.1080/10586458.2000.10504662),
  searches for curves of high rank in this family (up to rank 6). What is new here is only the Lean proof of the
  lower bounds and, in versions 2 to 6, of the exact ranks. The congruent numbers below 100 are classical; Tunnell's
  criterion decides them under the Birch and Swinnerton-Dyer conjecture, and the 2-descents above (and, for 82, a
  second descent) decide them unconditionally. The same holds for the congruent primes below 337; the list of
  version 6 agrees with `CN.rank`.
* L. Halbeisen and N. Hungerbühler, *Congruent number elliptic curves with rank at least two*,
  [arXiv:1809.02037](https://arxiv.org/abs/1809.02037), give an infinite family of these curves of rank at least 2.
* In Lean, the torsion of `E_n` and "congruent iff positive rank" were also proved, independently, by D. K. Angdinata in
  [LeanBridge](https://github.com/CBirkbeck/LeanBridge) (`CongruentNumber/Torsion.lean`, 29 October 2026).
* Certifying independence by points not divisible by 2 is a known method; [khwilson/verified-lcalc](https://github.com/khwilson/verified-lcalc)
  also certifies ranks of elliptic curves in Lean.
* Version 2 is built on two libraries under the Apache License 2.0, copied into this repository (see [NOTICE](NOTICE)):
  `RankCertificates/`, the 2-isogeny descent of P. M. Aronow in
  [pmaronow/ec567-palomar](https://github.com/pmaronow/ec567-palomar), which proves exact ranks 5 to 7 for other
  families of curves; and `EllipticCurves/`, M. Stoll's formalization of the Mordell–Weil theorem
  ([MichaelStollBayreuth/EllipticCurves](https://github.com/MichaelStollBayreuth/EllipticCurves)), in Aronow's version.
  The local conditions for `E_n`, the certificate checker and the certificates are new.
* The second descent for `n = 1513` and `2329` follows the classical method of A. Bremner and J. W. S. Cassels,
  *On the equation Y² = X(X² + p)*, Math. Comp. 42 (1984), 257–264,
  [doi:10.1090/S0025-5718-1984-0726003-4](https://doi.org/10.1090/S0025-5718-1984-0726003-4), here without Gaussian
  integers: the conic is parametrized directly.
* That 113 is not a congruent number is known: it follows from the direction of Tunnell's theorem that does not need
  the Birch and Swinnerton-Dyer conjecture, as noted by T. Evink, J. Top and J. D. Top, *A remark on prime (non)congruent
  numbers*, [arXiv:2105.01450](https://arxiv.org/abs/2105.01450), Section 3. N. Bruin and B. Hemenway, *On congruent
  primes and class numbers of imaginary quadratic fields*, Acta Arith. 159 (2013), 63–87,
  [doi:10.4064/aa159-1-4](https://doi.org/10.4064/aa159-1-4), give an algebraic criterion of non-congruence for primes
  `p ≡ 1 (mod 8)`, by a second descent on the isogenous curve and the Cassels–Tate pairing; the paper does not mention
  113, and that 113 satisfies its Theorem B is our own computation. Version 5 uses neither Tunnell's theorem nor the
  pairing: only a second descent over `ℚ` and `ℤ[i]` and a finite check. Nor does version 7.

## How it was written

The Lean code was written by an AI tool (Claude Code, Claude Opus 5.5) under the direction of the author, who is
responsible for it. The case files are generated by a script from the LMFDB generators; the script recomputes every
point and every non-square witness before writing it, and Lean checks all of them again. For version 2, the points
were found with PARI/GP (`ellrank`, `ellsaturation`) by [`scripts/gen_cert.py`](scripts/gen_cert.py); nothing PARI
computes is trusted, the Lean kernel checks every point and every certificate. For version 3 the cases of the second
descent are written by [`scripts/gen_second_descent.py`](scripts/gen_second_descent.py), and Lean checks each of them
again. For version 4 the files are written by the scripts named above; the reduction and the second descent for
`n = 82` were written by hand (in `scripts/T82b.lean.in`, `T82c.lean.in` and `t82_body.lean.in`, which `gen_82.py` copies), and
the local conditions and descents were first tried numerically, outside Lean. For version 5 the files of
`RankV2/Rank113/` are written by [`scripts/assemble_rank113.py`](scripts/assemble_rank113.py) from the inputs in
`scripts/rank113/`: the checks modulo 32, `113²` and 64 and their cases are generated (`gen_class113.py`,
`gen_class2.py`, `gen226.py`, `gen_cd.py`), the square-class lemmas and the glue were written as Lean proofs. For
version 6 the files are written by `gen_cert.py` (`ExactRankPrimes.lean`, `ExactRankBelow114.lean`), `gen_sd_small.py`
with `--module` and `--divide` (`ExactRankSD337.lean`), `gen_le113.py` (`RankLe113.lean`) and `gen_primes337.py`
(`PrimesBelow337.lean`); the lemma of
`SecondDescentDiv.lean` was written as a Lean proof. The lists of congruent numbers up to 113 and of congruent
primes below 337 were compared, before writing the statements, with `CN.rank` (and the primes with PARI/GP's
`ellrank`). For version 7 the files of `RankV2/HardPrimes/` are written by the scripts in `scripts/hardprimes/`:
`dp.py`, `d2p.py` and `d2.py` find the tangents and run, outside Lean, the same checks that Lean runs, and write the
data; `gen_cl.py`, `gen_cl3.py`, `gen_dp.py`, `gen_d2p.py`, `gen_d2.py` and `gen_rank.py` write the Lean files from
these data and from the files of 113. The three checks (`CheckDp.lean`, `CheckD2p.lean`, `CheckD2.lean`) and their
soundness were written as Lean proofs. The rank 0 of the six primes was compared with `CN.rank`. It has not had a
separate human review.

## Build

```sh
lake exe cache get
lake build
```

Lean `v4.35.0`, Mathlib pinned in `lakefile.toml`.

## License and attribution

CC BY-SA 4.0, see [LICENSE](LICENSE), because the case files are derived from LMFDB data, which is under that
licence:

> The LMFDB Collaboration, *The L-functions and modular forms database*, congruent number curves, data of
> Randall L. Rathbun, https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers (file `CN.MWgroup`).

What changed from the source: for each `n ≤ 3000` with at least two listed generators, two (or three) of them were
turned into a Lean theorem with its non-square witnesses. The definition of `congruentNumber` is copied from
formal-conjectures under the Apache License 2.0 ([LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt)). The folders
`EllipticCurves/` and `RankCertificates/` are adapted from works under the Apache License 2.0; see [NOTICE](NOTICE).
