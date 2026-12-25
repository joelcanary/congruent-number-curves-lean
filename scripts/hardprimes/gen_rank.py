"""Writes HardPrimes/P<p>/Rank.lean (E_p has rank 0, p is not congruent) from Rank113.lean. Usage: python gen_rank.py p"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.normpath(os.path.join(HERE, "..", "..")); DATA = os.path.join(HERE, "data")
import sys, re
p = int(sys.argv[1]); q2 = 2*p
src = open(REPO + "/CongruentNumberCurves/RankV2/Rank113.lean").read()
NS = f"CongruentNumberCurves.RankV2.HardPrimes.P{p}"
head_end = src.index("@[expose] public section")
body = src[head_end:]
body = body.replace("namespace CongruentNumberCurves.RankV2.Class113", f"namespace {NS}")
body = body.replace("end CongruentNumberCurves.RankV2.Class113", f"end {NS}")
body = body.replace("g2_class2 M e N hMe (by linear_combination h)", "D2.no_quart_d2 hMe (N := N) (by linear_combination h)")
body = body.replace("no_quart113_d113 hMe (N := N) (by linear_combination h)", "no_quart_dp hMe (N := N) (by linear_combination h)")
body = body.replace("g226_class226 M e N hMe (by linear_combination h)", "D2p.no_quart_d2p hMe (N := N) (by linear_combination h)")
body = body.replace("Class113.hasExactRank_E113", f"HardPrimes.P{p}.hasExactRank_E")
body = body.replace("hasExactRank_E113", "hasExactRank_E").replace("image_eq_113", "image_eq").replace("primes_113", "primes")
body = body.replace("rank_E113", f"rank_E{p}").replace("not_congruentNumber_113", f"not_congruentNumber_{p}")
body = body.replace("E_113", f"E_{p}").replace("h113", "hp").replace("h226", "h2p")
body = re.sub(r"\b226\b", str(q2), body); body = re.sub(r"\b113\b", str(p), body)
bad = [l for l in body.splitlines() if re.search(r"(?<![0-9])(113|226)(?![0-9])", l)]; assert not bad, bad
hdr = f'''/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.Basic
public import CongruentNumberCurves.RankV2.Scale
public import CongruentNumberCurves.RankV2.ExactRankSD
public import CongruentNumberCurves.RankV2.HardPrimes.P{p}.ClassDp
public import CongruentNumberCurves.RankV2.HardPrimes.P{p}.ClassD2p
public import CongruentNumberCurves.RankV2.HardPrimes.P{p}.ClassD2

/-! # The rank of `E_{p}` is 0, and {p} is not a congruent number (written by `gen_rank.py`)

For `n = {p}` the local conditions of the 2-isogeny descent leave the classes `2`, `{p}` and `{q2}` on
`E' : y² = x³ + 4·{p}²·x`. Each class `d` is excluded by showing that its quartic `N² = d·M⁴ + d·m²·e⁴` has no
solution with `M, e` coprime (`ClassDp`, `ClassD2p`, `ClassD2`). On `E` the image is the 2-torsion, so the rank of
`E_{p}(ℚ)` is 0 and, by `congruentNumber_iff_rank`, `{p}` is not a congruent number. Neither the conjecture of Birch
and Swinnerton-Dyer nor Tunnell's theorem is used.
-/

'''
out = hdr + body
d = REPO + f"/CongruentNumberCurves/RankV2/HardPrimes/P{p}"
open(d + "/Rank.lean", "w").write(out)
print(d + "/Rank.lean", len(out.splitlines()), "lines")
