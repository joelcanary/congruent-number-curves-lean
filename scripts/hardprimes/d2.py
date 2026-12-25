"""Class d = 2: finds the tangents and runs the exact p-adic check that Lean repeats (CheckD2).
Cases A (t1, t2) = (-1, -p) and B = (-p, -1); (r, s) = (1, 1), m = p. One rational tangent of the cone t1·M² = q1 and
one Gaussian tangent of t1·M² + i·t2·e² = (1 + i)(a + bi)². Six coordinates: T_A, S_A, σ±(T_G), σ±(S_G), with
σ±(i) = ±j mod p². Code of x mod p²: 4 if x ≡ 0; 2 + qr(x/p) if p ∣ x; qr(x) otherwise. Walk: bases (a0, 1), (1, 0)
mod p; M0, E0 mod p; u (lifts a or b), wH (Hensel variable), wF (free variable). A pair (κ, g) dies at p if no row is
compatible with its expected pattern (or its opposite). Writes data/d2_<p>.json.
Usage: [GPNB=B NPG=N] python d2.py p [BG=5] [QX=0]  (QX: a third prime; GPNB: search Gaussian points up to B)"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.normpath(os.path.join(HERE, "..", "..")); DATA = os.path.join(HERE, "data")
import sys, json, numpy as np, sympy as sp
sys.path.insert(0, HERE)
import tang, tangpts, gtan2 as gtan
import os
_gp = gtan.gpoints
NPG = int(os.environ.get('NPG', '40'))
gtan.gpoints = lambda *a, **k: _gp(*a, **{**k, 'want': NPG})
if os.environ.get('GPNB'):
    import gpn
    _GB = int(os.environ['GPNB'])
    gtan.gpoints = lambda t, m, G, r, s, B=5, want=40, t1=None, t2=None: gpn.points(t1, t2, _GB, NPG)
from math import gcd, isqrt
p = int(sys.argv[1]); BG = int(sys.argv[2]) if len(sys.argv) > 2 else 5; QX = int(sys.argv[3]) if len(sys.argv) > 3 else 0
P2 = p*p
def rep(n):
    for x in range(1, int(n**.5)+1):
        y2 = n - x*x; y = int(round(y2**.5))
        if y*y == y2 and y > 0 and x % 2 == 1 and y % 2 == 0: return (x, y)
rp, sp_ = rep(p); r = s = 1
def q1(a, b): return (a*a-b*b) - 2*a*b
def q2(a, b): return (a*a-b*b) + 2*a*b
def gmul(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
KA = [1, -1, 2, -2, p, -p, 2*p, -2*p]
CV = [(u, a1, a2, a3) for u in range(4) for a1 in (0, 1) for a2 in (0, 1) for a3 in (0, 1)]
U = [(1, 0), (0, 1), (-1, 0), (0, -1)]; QG = [(1, 1), (rp, sp_), (rp, -sp_)]
if QX:
    qr_, qs_ = rep(QX) if QX % 8 == 1 else next((x, y) for x in range(1, QX) for y in range(1, QX) if x*x+y*y == QX and x % 2)
    KA = KA + [QX*k for k in KA]; QG = QG + [(qr_, qs_), (qr_, -qs_)]
    CV = [(u,) + b for u in range(4) for b in __import__("itertools").product((0, 1), repeat=5)]
def kg(x):
    k = U[x[0]]
    for j in range(len(QG)):
        if x[1+j]: k = gmul(k, QG[j])
    return k
PR = {2, p} | ({QX} if QX else set())
def sqz(x):
    f = 1
    for q in PR:
        if x % (q*q) == 0: f *= q
    return f
def red(x):
    while sqz(x) > 1: x //= sqz(x)**2
    return x
def redG(c, x): return ((c[0]+x[0]) % 4,) + tuple(a ^ b for a, b in zip(c[1:], x[1:]))
QRm = np.zeros(p, np.int64); QRm[np.unique(np.arange(1, p)**2 % p)] = 1
def code(x):
    x %= P2
    if x == 0: return 4
    if x % p == 0: return 2 + int(QRm[(x//p) % p])
    return int(QRm[x % p])
j = (-rp * pow(sp_, -1, p)) % p
for _ in range(3): j = (j - (j*j+1)*pow(2*j, -1, P2)) % P2
assert (j*j + 1) % P2 == 0 and (rp + sp_*j) % p == 0
def sg(z, sgn): return z[0] + sgn*j*z[1]
def puntos_f(f, t, B=3000, want=40):
    out = []; A = np.arange(-B, B+1, dtype=np.int64)
    for bb in range(0, B+1):
        q = f(A, bb); v = q // t; mk = (q % t == 0) & (v >= 0)
        for aa, vv in zip(A[mk], v[mk]):
            x = isqrt(int(vv))
            if x*x == vv and gcd(gcd(int(aa), bb), x) == 1 and (aa or bb): out += [(x, int(aa), bb), (-x, int(aa), bb)]
        if len(out) >= 2*want: break
    out.sort(key=lambda z: max(map(abs, z))); return out
def primes_ok(n): return n != 0 and set(sp.factorint(abs(n))) <= PR
def adj3(rows):
    Mx = sp.Matrix(rows); d = sp.expand(Mx.det()); A = Mx.adjugate(); return d, [[sp.expand(A[i, jj]) for jj in range(3)] for i in range(3)]
def gz(z): return (int(sp.re(z)), int(sp.im(z)))
M_, a_, b_ = tang.X
out = dict(p=p, rp=rp, sp=sp_, QX=QX, j=j, cases={})
todo = True
for name, t1, t2 in (("A", -1, -p), ("B", -p, -1)):
    Qe = t1*M_**2 - q1(a_, b_)
    tl = tang.tangents(Qe, B=60, PR=tuple(sorted(PR)), want=4) + tangpts.tangents_pts(Qe, puntos_f(lambda A, bb: q1(A, bb), t1), PR=tuple(sorted(PR)), want=4)
    tA = None
    for o in tl:
        d, A = adj3([list(o["T"]), list(o["S"]), list(o["R"])])
        if o["c"] in KA and primes_ok(int(d)):
            tA = dict(T=list(o["T"]), S=list(o["S"]), R=list(o["R"]), c=o["c"], D=int(o["D"]), det=int(d), adj=[[int(v) for v in row] for row in A]); break
    tG = None
    for gt in gtan.gtangents(0, 0, 1, r, s, PR=PR, B=BG, want=6, t1=t1, t2=t2):
        c = gz(gt["c"])
        # c = kg(x)·μ²: μ is moved into R
        ex = []; w = c; mu = (1, 0)
        for q in QG:
            k = 0
            while True:
                n = q[0]*q[0] + q[1]*q[1]; z = gmul(w, (q[0], -q[1]))
                if z[0] % n or z[1] % n: break
                w = (z[0]//n, z[1]//n); k += 1
            ex.append(k % 2)
            for _ in range(k // 2): mu = gmul(mu, q)
        if w not in U: continue
        cx = (U.index(w),) + tuple(ex)
        assert gmul(kg(cx), gmul(mu, mu)) == c
        Rr = [gmul(mu, gz(z)) for z in gt["R"]]
        Rs = [sp.Integer(z[0]) + sp.I*z[1] for z in Rr]
        d, A = adj3([gt["T"], gt["S"], Rs])
        tG = dict(T=[gz(z) for z in gt["T"]], S=[gz(z) for z in gt["S"]], R=Rr, c=kg(cx), cx=cx, D=int(gt["D"]), det=gz(d), adj=[[gz(v) for v in row] for row in A]); break
    if tA is None or tG is None: print(name, "no tangent (rational, Gaussian):", tA is None, tG is None); todo = False; continue
    def gl(L, M, e, a, b):
        return (L[0][0]*M + L[1][0]*e + L[2][0]*a - L[2][1]*b, L[0][1]*M + L[1][1]*e + L[2][1]*a + L[2][0]*b)
    def row(a, b, M, e):
        TA = tA["T"][0]*M + tA["T"][1]*a + tA["T"][2]*b; SA = tA["S"][0]*M + tA["S"][1]*a + tA["S"][2]*b
        RA = tA["R"][0]*M + tA["R"][1]*a + tA["R"][2]*b
        TG, SG, RG = gl(tG["T"], M, e, a, b), gl(tG["S"], M, e, a, b), gl(tG["R"], M, e, a, b)
        c = [code(TA), code(SA), code(sg(TG, 1)), code(sg(TG, -1)), code(sg(SG, 1)), code(sg(SG, -1))]
        dA = (TA % P2 == 0) and (RA % P2 == 0)
        dG = all(v % P2 == 0 for v in (sg(TG, 1), sg(TG, -1), sg(RG, 1), sg(RG, -1)))
        return tuple(c), dA, dG
    rows = set(); nrow = ndeg = 0; nt = 0
    for (a0, b0) in [(x, 1) for x in range(p)] + [(1, 0)]:
        for M0 in range(p):
            if (t1*M0*M0 - q1(a0, b0)) % p: continue
            for E0 in range(p):
                if (t2*E0*E0 - q2(a0, b0)) % p or (M0 == 0 and E0 == 0): continue
                nt += 1
                for u in range(p):
                    a, b = (a0 + p*u, 1) if b0 == 1 else (1, p*u)
                    # the equation with p: depends only on the base of the free variable
                    if name == "A":
                        if (t2*E0*E0 - q2(a, b)) % P2: continue
                        Hs = [w for w in range(p) if (t1*(M0+p*w)**2 - q1(a, b)) % P2 == 0]
                        for w in Hs:
                            for wf in range(p):
                                c, dA, dG = row(a, b, M0 + p*w, E0 + p*wf); rows.add(c); nrow += 1; ndeg += dA or dG
                    else:
                        if (t1*M0*M0 - q1(a, b)) % P2: continue
                        Hs = [w for w in range(p) if (t2*(E0+p*w)**2 - q2(a, b)) % P2 == 0]
                        for w in Hs:
                            for wf in range(p):
                                c, dA, dG = row(a, b, M0 + p*wf, E0 + p*w); rows.add(c); nrow += 1; ndeg += dA or dG
    def isq(n): return n >= 0 and isqrt(n)**2 == n
    def falla(a, b):
        out = []
        for nm_, tt, qq in (("M", t1, q1(a, b)), ("e", t2, q2(a, b))):
            if qq % tt: out.append((nm_, "div")); continue
            n = qq // tt
            if not isq(n): out.append((nm_, n))
        return out
    TT, RR = tA["T"], tA["R"]
    c1, c2 = RR[0]*TT[1] - TT[0]*RR[1], RR[0]*TT[2] - TT[0]*RR[2]
    g = gcd(c1, c2); A_, B_ = -c2//g, c1//g
    degA = falla(A_, B_)
    L = tG["T"] + [None]; Mx = sp.Matrix([[tG[k][0][0], tG[k][1][0], tG[k][2][0], -tG[k][2][1]] for k in ("T", "R")] + [[tG[k][0][1], tG[k][1][1], tG[k][2][1], tG[k][2][0]] for k in ("T", "R")])
    ns = Mx.nullspace()
    if not ns: degG = "rango 4"
    else:
        v = ns[0]; den = sp.ilcm(*[sp.fraction(x)[1] for x in v]); v = [int(x*den) for x in v]
        gg = gcd(v[2], v[3]); degG = ("recta", len(ns), falla(v[2]//gg, v[3]//gg) if gg else "a=b=0")
    print(f"   degenerate A: (a,b) = ±({A_}, {B_}), fails {degA}; G: {degG}", flush=True)
    tA["deg"] = [A_, B_, degA]; tG["deg"] = str(degG)
    def flip(v): return tuple(4 if x == 4 else (x ^ 1) for x in v)
    rows |= {flip(v) for v in rows}
    cG = tG["c"]
    def expect(k, x):
        g = kg(x); g2 = kg(redG(tG["cx"], x))
        return (code(k), code(red(tA["c"]*k)), code(sg(g, 1)), code(sg(g, -1)), code(sg(g2, 1)), code(sg(g2, -1)))
    def compat(e, v): return all(y == 4 or x == y for x, y in zip(e, v))
    vivas = [(k, x) for k in KA for x in CV if any(compat(expect(k, x), v) for v in rows)]
    print(f"p={p} q={QX} {name}: tuples mod p {nt}, rows {nrow}, degenerate {ndeg}, patterns {len(rows)}, alive at p {len(vivas)}/{len(KA)*len(CV)}", flush=True)
    out["cases"][name] = dict(t1=t1, t2=t2, tA=tA, tG=tG, vivas=vivas)
json.dump(out, open(DATA + f"/d2_{p}.json", "w"))
