# Tangents to the Gaussian cone Q_i = t(M^2 + i m e^2) - G (r+si) L^2  (variables M, e, L over Z[i]).
# D*Q_i = T*S - c*R^2 with T, S, R Gaussian linear forms; on the curve T*S = c*R^2.
import sympy as sp
from itertools import product
from math import gcd
I = sp.I
X = sp.symbols('x0 x1 x2')   # M, e, L
def gmul(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def gnorm(x): return x[0]*x[0]+x[1]*x[1]
def gdivexact(x, y):
    n = gnorm(y); z = gmul(x, (y[0], -y[1]))
    if z[0] % n or z[1] % n: return None
    return (z[0]//n, z[1]//n)
def gsqrt(w):
    # exact Gaussian square root, if there is one
    n = gnorm(w); from math import isqrt
    rn = isqrt(n)
    if rn*rn != n: return None
    # x^2 - y^2 = w0, x^2 + y^2 = rn
    if (rn + w[0]) % 2: return None
    x2 = (rn + w[0])//2; y2 = (rn - w[0])//2
    x, y = isqrt(x2), isqrt(y2)
    if x*x != x2 or y*y != y2: return None
    for sx, sy in ((x, y), (x, -y)):
        if gmul((sx, sy), (sx, sy)) == tuple(w): return (sx, sy)
    return None
def ggcd(a, b):
    while b != (0, 0):
        n = gnorm(b); z = gmul(a, (b[0], -b[1]))
        q = (round(z[0]/n), round(z[1]/n))
        r = (a[0]-gmul(q, b)[0], a[1]-gmul(q, b)[1])
        a, b = b, r
    return a
def gpoints(t, m, G, r, s, B=5, want=40, t1=None, t2=None):
    if t1 is None: t1, t2 = t, t*m
    out = []
    rs = (G*r, G*s)
    rng = range(-B, B+1)
    for M0 in product(rng, rng):
        for e0 in product(rng, rng):
            if M0 == (0, 0) and e0 == (0, 0): continue
            lhs = (t1*gmul(M0, M0)[0] + gmul((0, t2), gmul(e0, e0))[0],
                   t1*gmul(M0, M0)[1] + gmul((0, t2), gmul(e0, e0))[1])
            w = gdivexact(lhs, rs)
            if w is None: continue
            L0 = gsqrt(w)
            if L0 is None: continue
            out.append((M0, e0, L0))
    out.sort(key=lambda p: sum(abs(c) for z in p for c in z))
    return out[:want]
import itertools as _it
DIRS = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)] + [d for d in _it.product(range(-2,3), repeat=3) if any(d) and d not in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]]
def gc(z): return z[0] + z[1]*I
def norm_primes(z):
    n = abs(int(sp.expand(z*sp.conjugate(z))))
    return set(sp.factorint(n)) if n else None
def gtangents(t, m, G, r, s, PR={2, 113}, B=5, want=3, t1=None, t2=None):
    if t1 is None: t1, t2 = t, t*m
    Mv, ev, Lv = X
    Q = t1*Mv**2 + I*t2*ev**2 - G*(r + s*I)*Lv**2
    res = []
    for (M0, e0, L0) in gpoints(t, m, G, r, s, B, t1=t1, t2=t2):
        P0 = [gc(M0), gc(e0), gc(L0)]
        grad = [sp.expand(sp.diff(Q, z).subs(dict(zip(X, P0)))/2) for z in X]
        gi = [(int(sp.re(g)), int(sp.im(g))) for g in grad]
        g = (0, 0)
        for x in gi: g = ggcd(g, x)
        gi = [gdivexact(x, g) for x in gi]
        T = [gc(x) for x in gi]
        Tex = sum(c*z for c, z in zip(T, X))
        for ev_ in DIRS:
            Rv = [sp.expand(sp.Matrix([list(ev_), P0, [1 if i == j else 0 for j in range(3)]]).det()) for i in range(3)]
            if all(v == 0 for v in Rv): continue
            Rex = sum(c*z for c, z in zip(Rv, X))
            if sp.Matrix([T, Rv]).rank() < 2: continue
            z = next(zz for zz, c in zip(X, T) if c != 0)
            sol = sp.solve(Tex, z)[0]
            num = sp.expand(Q.subs(z, sol)); den = sp.expand(Rex.subs(z, sol)**2)
            beta = sp.nsimplify(sp.simplify(num/den))
            if beta.free_symbols: continue
            br, bi = sp.Rational(sp.re(beta)), sp.Rational(sp.im(beta))
            rest = sp.Poly(sp.expand(Q - beta*Rex**2), *X, domain='QQ_I')
            Sq, rem = sp.div(rest, sp.Poly(Tex, *X, domain='QQ_I'))
            if not rem.is_zero: continue
            Sv = [sp.nsimplify(Sq.as_expr().coeff(zz)) for zz in X]
            dens = [sp.Rational(sp.re(v)).q for v in Sv + [beta]] + [sp.Rational(sp.im(v)).q for v in Sv + [beta]]
            D = sp.ilcm(*dens)
            Sv = [sp.expand(D*v) for v in Sv]; c = sp.expand(D*beta)
            # D*Q = T*S + c R^2  => on the curve T*S = -c R^2
            assert sp.expand(D*Q - (Tex*sum(a_*z_ for a_, z_ in zip(Sv, X)) + c*Rex**2)) == 0
            det = sp.expand(sp.Matrix([T, Sv, Rv]).det())
            pd, pc = norm_primes(det), norm_primes(c)
            if pd is not None and pd <= PR and (pc is None or pc <= PR):
                res.append(dict(P0=(M0, e0, L0), T=T, S=Sv, R=Rv, c=-c, D=D, det=det))
                break
        if len(res) >= want: break
    return res
if __name__ == "__main__":
    for t in (2, 226):
        print(t, gtangents(t, 1, 1, 15, 1, want=2))
