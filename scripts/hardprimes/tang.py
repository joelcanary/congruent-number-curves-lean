# Rational tangents to a cone Q(x0,x1,x2) = 0 (integral ternary quadratic form):
# finds small points P0, T = grad Q(P0), R linear with R(P0) = 0, and S, c with den*Q = T*S + c*R^2.
# Returns those whose det(T,S,R) and c have their primes in PR.
import sympy as sp
from math import gcd
from itertools import product
X = sp.symbols('x0 x1 x2')
def primes_ok(n, PR):
    n = abs(int(n))
    if n == 0: return False
    return set(sp.factorint(n)) <= set(PR)
def tangents(Qexpr, B=40, PR=(2, 113), want=4, extra=()):
    Q = sp.Poly(Qexpr, *X)
    out = []
    pts = []
    rng = range(-B, B+1)
    # solve for x0: Q = A x0^2 + ...; look for (x1,x2) with Q(x0,x1,x2) = 0, x0 an integer
    for x1, x2 in product(rng, range(0, B+1)):
        if gcd(x1, x2) != 1: continue
        pol = sp.Poly(Qexpr.subs({X[1]: x1, X[2]: x2}), X[0])
        for r in sp.roots(pol, filter='Z'):
            pts.append((int(r), x1, x2))
    pts.sort(key=lambda p: max(map(abs, p)))
    for P0 in pts:
        g = [int(sp.diff(Qexpr, z).subs(dict(zip(X, P0)))) for z in X]
        gg = gcd(gcd(g[0], g[1]), g[2])
        if gg == 0: continue
        T = [v // gg for v in g]
        Tex = sum(c*z for c, z in zip(T, X))
        for e in ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,-1,0),(1,0,-1),(0,1,-1)) + tuple(extra):
            R = sp.Matrix([list(e), list(P0)]).T  # columns
            Rv = [sp.Matrix([list(e), list(P0), [1 if i == j else 0 for j in range(3)]]).det() for i in range(3)]
            gr = gcd(gcd(int(Rv[0]), int(Rv[1])), int(Rv[2]))
            if gr == 0: continue
            Rv = [int(v)//gr for v in Rv]
            Rex = sum(c*z for c, z in zip(Rv, X))
            if sp.Matrix([T, Rv]).rank() < 2: continue
            # beta such that T divides Q - beta R^2
            z = next(zz for zz, c in zip(X, T) if c)
            sol = sp.solve(Tex, z)[0]
            num = sp.expand(Qexpr.subs(z, sol)); den = sp.expand(Rex.subs(z, sol)**2)
            beta = sp.cancel(num/den)
            if not beta.is_number: continue
            beta = sp.Rational(beta)
            D = beta.q
            S, rem = sp.div(sp.Poly(sp.expand(D*Qexpr - D*beta*Rex**2), *X), sp.Poly(Tex, *X))
            if not rem.is_zero: continue
            Sv = [int(S.as_expr().coeff(zz)) for zz in X]
            c = -int(D*beta)   # on Q = 0: T*S = c*R^2  (D*Q = T*S - c R^2; see the check)
            assert sp.expand(D*Qexpr - (Tex*S.as_expr() - c*Rex**2)) == 0
            det = sp.Matrix([T, Sv, Rv]).det()
            if primes_ok(det, PR) and (c == 0 or primes_ok(c, PR + (1,)) or abs(c) == 1):
                out.append(dict(P0=P0, T=T, S=Sv, R=Rv, c=c, D=D, det=int(det)))
                if len(out) >= want: return out
    return out
if __name__ == "__main__":
    import sys
    a, b, M = X[1], X[2], X[0]
    def q1(r, s, a, b): return r*(a*a-b*b) - 2*s*a*b
    print(tangents(-2*M**2 - q1(15, 1, a, b), B=20, want=2))
