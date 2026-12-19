"""Generate rank certificates for E_m : y^2 = x^3 - m^2 x (m squarefree).

For each m: the primes of the two ambient spaces, the rows (local conditions proved in
Lean), and points on E and on E' : y^2 = x^3 + 4 m^2 x whose classes span the row kernel.
Writes a Lean file whose theorems are checked by `decide +kernel`.

usage: python3 gen_cert.py OUT.lean MODULE m1 m2 ...
"""
import math
import sys
from fractions import Fraction
import cypari2

pari = cypari2.Pari()
pari.allocatemem(400 * 10**6)
pari.default("nbthreads", 1)


def primes_of(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def legendre_bit(p, a):
    return pow(a % p, p // 2, p) != 1


def rows_E(m, P):
    rows = []
    for p in P:
        if p % 4 == 1:
            rows.append(("charVal", p, legendre_bit(p, m // p)))
    if m % 8 in (1, 7):
        rows.append(("two",))
    return rows


def rows_Ep(m, Q):
    rows = [("real",)]
    for p in Q:
        if p == 2:
            continue
        if p % 4 == 3:
            rows.append(("parity", p))
            rows.append(("charVal", p, False))
        else:
            c = legendre_bit(p, 2 * m // p) ^ (p // 4 % 2 == 1)
            rows.append(("charVal", p, c))
    rows.append(("minusOne",))
    if m % 8 in (3, 5) or m % 4 == 2:
        rows.append(("parity", 2))
    if m % 4 == 2:
        rows.append(("two",))
    return rows


def entry(row, c):
    k = row[0]
    if k == "real":
        return c < 0
    if k == "parity":
        return c == row[1]
    if k == "charVal":
        return row[2] if c == row[1] else legendre_bit(row[1], c)
    if k == "minusOne":
        return True if c == -1 else (False if c == 2 else c % 4 == 3)
    if k == "two":
        return False if c in (-1, 2) else c % 8 in (3, 5)


def code_of_bits(bits):
    return sum(1 << i for i, b in enumerate(bits) if b)


def row_code(row, P):
    return code_of_bits([entry(row, c) for c in [-1] + P])


def kernel(width, codes):
    out = []
    for v in range(2 ** width):
        if all(bin(v & r).count("1") % 2 == 0 for r in codes):
            out.append(v)
    return out


def span(gens):
    s = [0]
    for g in gens:
        s = s + [g ^ c for c in s]
    return sorted(s)


def squarefree_class(q, P):
    """Signed squarefree part of the rational q, as a code on (-1, P), and s with q = d s^2."""
    q = Fraction(q)
    num, den = q.numerator, q.denominator
    n = num * den  # same class as q, since den^2 is a square
    sign = n < 0
    n = abs(n)
    d = 1
    bits = [sign]
    for p in P:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        bits.append(e % 2 == 1)
        if e % 2 == 1:
            d *= p
    # what is left must be a square
    r = isqrt(n)
    if r * r != n:
        raise ValueError(f"class of {q} not supported on {P}")
    dd = -d if sign else d
    s2 = q / dd
    ra, rb = isqrt(s2.numerator), isqrt(s2.denominator)
    assert ra * ra == s2.numerator and rb * rb == s2.denominator, (q, dd)
    return code_of_bits(bits), Fraction(ra, rb)


def points(b):
    E = pari.ellinit([0, 0, 0, b, 0])
    r = pari.ellrank(E)
    pts = list(r[3])
    if len(pts) > 0:
        pts = list(pari.ellsaturation(E, pts, 200))
    tors = pari.elltors(E)
    tpts = list(tors[2])
    out = []
    for pt in tpts + pts:
        x, y = Fraction(str(pt[0])), Fraction(str(pt[1]))
        out.append((x, y))
    return out, int(r[0]), int(r[1])


def rat_sqrt(q):
    q = Fraction(q)
    if q < 0:
        return None
    a, b = q.numerator, q.denominator
    ra, rb = isqrt(a), isqrt(b)
    if ra * ra == a and rb * rb == b:
        return Fraction(ra, rb)
    return None


def isqrt(n):
    if n < 0:
        return -1
    return math.isqrt(n)


def combos(b, pts):
    """All sums of subsets of the given points on y^2 = x^3 + b x (pari), as (x, y)."""
    E = pari.ellinit([0, 0, 0, b, 0])
    acc = [pari("[0]")]
    for (x, y) in pts:
        P = pari(f"[{x.numerator}/{x.denominator}, {y.numerator}/{y.denominator}]")
        acc = acc + [pari.elladd(E, Q, P) for Q in acc]
    out = []
    for Q in acc:
        if len(Q) == 2:
            out.append((Fraction(str(Q[0])), Fraction(str(Q[1]))))
    return out


def lift(b, pts):
    """Points on y^2 = x^3 - 4 b x lifting points of y^2 = x^3 + b x through the 2-isogeny
    (x = (X^2 - 4 b) / (4 X)), available when x is a nonzero square."""
    bp = -4 * b
    out = []
    for (x, y) in combos(b, pts):
        if x == 0:
            continue
        t = rat_sqrt(x)
        if t is None:
            continue
        for sgn in (1, -1):
            X = 2 * x + sgn * 2 * y / t
            if X == 0:
                continue
            Y = rat_sqrt(X ** 3 + bp * X)
            if Y is not None:
                out.append((X, Y))
    return out


def choose_gens(b, P, pts, target):
    """Points with independent classes; the span must equal the target kernel."""
    chosen, codes = [], []
    cur = [0]
    for (x, y) in pts:
        assert y * y == x ** 3 + b * x
        val = Fraction(b) if x == 0 else x
        code, s = squarefree_class(val, P)
        if code in cur:
            continue
        chosen.append((x, y, s, code))
        codes.append(code)
        cur = span(codes)
    if cur != sorted(target):
        return None
    return chosen


def row_lean(row):
    k = row[0]
    if k == "charVal":
        return f".charVal {row[1]} {'true' if row[2] else 'false'}"
    if k == "parity":
        return f".parity {row[1]}"
    return "." + k


def gen_lean(g, b, cols):
    """The point as integers: x = X / Z^2, y = Y / Z^3, and (X, or b when X = 0) = mask * S^2."""
    x, y, s, code = g
    Z = isqrt(x.denominator)
    assert Z * Z == x.denominator
    X = x.numerator
    Y = y * Z ** 3
    assert Y.denominator == 1
    Y = Y.numerator
    assert Y * Y == X ** 3 + b * X * Z ** 4
    v = b if X == 0 else X
    mask = 1
    for i, c in enumerate(cols):
        if code >> i & 1:
            mask *= c
    q = v // mask
    assert q * mask == v and q > 0
    S = isqrt(q)
    assert S * S == q
    return f"⟨{X}, {Y}, {Z}, {S}, {code}⟩"


def certificate(m):
    P = primes_of(m)
    Q = primes_of(2 * m)
    rE, rEp = rows_E(m, P), rows_Ep(m, Q)
    kE = kernel(len(P) + 1, [row_code(r, P) for r in rE])
    kEp = kernel(len(Q) + 1, [row_code(r, Q) for r in rEp])
    ptsE, lo, hi = points(-m * m)
    ptsEp, lo2, hi2 = points(4 * m * m)
    # lifts through the dual isogenies fill classes that ellrank may miss
    ptsEp = ptsEp + lift(-m * m, ptsE)
    # the dual lift lands on y^2 = x^3 - 16 m^2 x; (X, Y) -> (X/4, Y/8) takes it to E_m
    ptsE = ptsE + [(X / 4, Y / 8) for (X, Y) in lift(4 * m * m, ptsEp)]
    gE = choose_gens(-m * m, P, ptsE, kE)
    gEp = choose_gens(4 * m * m, Q, ptsEp, kEp)
    info = dict(m=m, P=P, Q=Q, kE=len(kE), kEp=len(kEp), rank=(lo, hi), rank2=(lo2, hi2))
    if gE is None or gEp is None:
        return None, info
    r = len(gE) + len(gEp) - 2
    info["r"] = r
    return (P, Q, rE, rEp, gE, gEp, r), info


def lean_theorem(m, cert):
    P, Q, rE, rEp, gE, gEp, r = cert
    lines = [
        f"/-- `E_{m}` has rank exactly {r}. -/",
        f"theorem hasExactRank_E{m} : HasExactRank (twoTorsionModel 0 (-({m} : ℚ) ^ 2)) {r} :=",
        f"  hasExactRank_of_checkCurve (m := {m}) (P := {P}) (Q := {Q})",
        f"    (rowsE := [{', '.join(row_lean(x) for x in rE)}])",
        f"    (rowsEp := [{', '.join(row_lean(x) for x in rEp)}])",
        f"    (gensE := [{', '.join(gen_lean(g, -m * m, [-1] + P) for g in gE)}])",
        f"    (gensEp := [{', '.join(gen_lean(g, 4 * m * m, [-1] + Q) for g in gEp)}])",
        "    (by decide +kernel)",
        "",
    ]
    return "\n".join(lines)


def main():
    out, module = sys.argv[1], sys.argv[2]
    ms = [int(a) for a in sys.argv[3:]]
    body = []
    for m in ms:
        cert, info = certificate(m)
        print(info, flush=True)
        if cert is None:
            print(f"  m={m}: points do not span the kernel, skipped", flush=True)
            continue
        body.append(lean_theorem(m, cert))
    header = f"""/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.Assemble

/-! # Exact ranks: certificates checked by the kernel

Generated by `gen_cert.py`. Each theorem is one call to `hasExactRank_of_checkCurve` with
a certificate that the kernel checks by evaluation.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.{module}

open RankCertificates CongruentNumberCurves.RankV2

"""
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        f.write(header + "\n".join(body) + f"\nend CongruentNumberCurves.RankV2.{module}\n")


if __name__ == "__main__":
    main()
