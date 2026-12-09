# Congruent-number curves: torsion, the rank criterion, and certified ranks

Lean 4 proofs, with Mathlib, about the curves `E_n : y² = x³ − n²x` over `ℚ`. A natural number `n` is *congruent* if
it is the area of a right triangle with rational sides.

| Result | Lean name | File |
|---|---|---|
| For every rational `n ≠ 0`, a point of `E_n(ℚ)` has finite order iff `2P = 0` | `CongruentNumberCurves.isOfFinAddOrder_iff` | `CongruentNumberCurves/Basic.lean` |
| The points of finite order are `O`, `(0, 0)`, `(n, 0)`, `(−n, 0)` | `CongruentNumberCurves.isOfFinAddOrder_some_iff` | `CongruentNumberCurves/Basic.lean` |
| For every natural `n ≠ 0`: `n` is congruent ⟺ `E_n(ℚ)` has positive rank | `CongruentNumberCurves.congruentNumber_iff_rank` | `CongruentNumberCurves/Basic.lean` |
| `rank E_n(ℚ) ≥ 2` for 229 values of `n ≤ 3000` | `CongruentNumberCurves.two_le_rank_E<n>` | `CongruentNumberCurves/Rank2Upto*.lean` |
| `rank E_n(ℚ) ≥ 3` for `n = 1254, 2605, 2774` | `CongruentNumberCurves.three_le_rank_E<n>` | `CongruentNumberCurves/Rank3.lean` |

In all, 235 theorems: the three general results and 232 rank certificates (229 of rank ≥ 2 and 3 of rank ≥ 3) for
229 distinct values of `n`; the three values of rank 3 are among the 229.

These 229 values of `n` are **all** the `n ≤ 3000` whose curve has rank at least 2 in the
[LMFDB](https://www.lmfdb.org/) congruent-number data (computed by R. Rathbun), and the points are the generators listed
there. So, for each of them, the Lean lower bound reaches the rank recorded in the LMFDB.

The statements, with the two definitions they use, are in [`Challenge.lean`](Challenge.lean); [`Solution.lean`](Solution.lean)
imports the proofs. No `sorry`, no `native_decide`; every result depends only on `propext`, `Classical.choice` and
`Quot.sound`.

Registered in Palomar as [PALOMAR-2026-12-04-000045](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000045)
(commit `515852d`, Lean and Mathlib 4.35.0).

## What is not proved

* **Upper bounds.** Only lower bounds for the rank are proved. That the 229 values are *all* the `n ≤ 3000` with rank
  at least 2, and that the ranks are exactly 2 or 3, comes from the LMFDB, not from this repository.
* Nothing about the Birch and Swinnerton-Dyer conjecture or Tunnell's theorem.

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
  lower bounds.
* L. Halbeisen and N. Hungerbühler, *Congruent number elliptic curves with rank at least two*,
  [arXiv:1809.02037](https://arxiv.org/abs/1809.02037), give an infinite family of these curves of rank at least 2.
* In Lean, the torsion of `E_n` and "congruent iff positive rank" were proved first, independently, by D. K. Angdinata in
  [LeanBridge](https://github.com/CBirkbeck/LeanBridge) (`CongruentNumber/Torsion.lean`, 29 October 2026).
* Certifying independence by points not divisible by 2 is a known method; other Lean developments certify ranks of
  elliptic curves, for example [khwilson/verified-lcalc](https://github.com/khwilson/verified-lcalc) and
  [pmaronow/ec567-palomar](https://github.com/pmaronow/ec567-palomar).

## How it was written

The Lean code was written by an AI tool (Claude Code, Claude Opus 5.5) under the direction of the author, who is
responsible for it. The case files are generated by a script from the LMFDB generators; the script recomputes every
point and every non-square witness before writing it, and Lean checks all of them again. It has not had a separate
human review.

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
formal-conjectures under the Apache License 2.0 ([LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt)).
