"""Class d = 2p: finds the tangents and runs the exact check that Lean repeats (CheckD2p); writes data/d2p_<p>.json.
reduce with (r, s) = (rp + sp, sp - rp), m = 1: t M^2 = q1(r,s,a,b), t e^2 = q2(r,s,a,b), residues mod 64.
Tangents: cone A (t M^2 - q1, variables M,a,b), cone E (t e^2 - q2, variables e,a,b), Gaussian cone
G = t M^2 + i t e^2 - (r + s i)(a + b i)^2 (variables M, e, L). A tangent allows a residue if it is degenerate
(T = R = 0) or if T and S are in the classes (k, red(c k)). Greedy choice. Usage: python d2p.py p [BG=7]"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.normpath(os.path.join(HERE, "..", "..")); DATA = os.path.join(HERE, "data")
import sys, json, numpy as np, sympy as sp
sys.path.insert(0, HERE)
import tang, tangpts, gtan
from math import gcd, isqrt
p = int(sys.argv[1]); BG = int(sys.argv[2]) if len(sys.argv) > 2 else 7; P = 64
def rep(n):
    for x in range(1, int(n**.5)+1):
        y2 = n - x*x; y = int(round(y2**.5))
        if y*y == y2 and y > 0 and x % 2 == 1 and y % 2 == 0: return (x, y)
rp, sp_ = rep(p); r, s = rp + sp_, sp_ - rp
def q1(r, s, a, b): return r*(a*a-b*b) - 2*s*a*b
def q2(r, s, a, b): return s*(a*a-b*b) + 2*r*a*b
KL = [1, -1, 2, -2, p, -p, 2*p, -2*p]
def sqz(x): return (2 if x % 4 == 0 else 1) * (p if x % (p*p) == 0 else 1)
def red(x): return x // (sqz(x)**2)
# Gaussian classes: x = (u, e1, e2, e3), kg(x) = i^u (1+i)^e1 pi^e2 pibar^e3
def gmul(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
U = [(1, 0), (0, 1), (-1, 0), (0, -1)]; QG = [(1, 1), (rp, sp_), (rp, -sp_)]
def kg(x):
    k = U[x[0]]
    for j in range(3):
        if x[1+j]: k = gmul(k, QG[j])
    return k
CV = [(u, a1, a2, a3) for u in range(4) for a1 in (0, 1) for a2 in (0, 1) for a3 in (0, 1)]
KGD = {kg(x): x for x in CV}
def redG(c, x): return ((c[0]+x[0]) % 4, c[1]^x[1], c[2]^x[2], c[3]^x[3])
# tables mod 64
R_ = np.arange(P)
def tab(k): t_ = np.zeros(P, bool); t_[np.unique(k*R_*R_ % P)] = True; return t_
SQ = sorted({((x*x-y*y) % P, (2*x*y) % P) for x in range(P) for y in range(P)})
def gtab(k):
    t_ = np.zeros(P*P, bool)
    for (x, y) in SQ: t_[((k[0]*x-k[1]*y) % P)*P + (k[0]*y+k[1]*x) % P] = True
    return t_
from puntos import puntos
def puntos_f(f, t, B=3000, want=40):
    out = []; A = np.arange(-B, B+1, dtype=np.int64)
    for bb in range(0, B+1):
        q = f(A, bb); v = q // t; mk = (q % t == 0) & (v >= 0)
        for aa, vv in zip(A[mk], v[mk]):
            x = isqrt(int(vv))
            if x*x == vv and gcd(gcd(int(aa), bb), x) == 1 and (aa or bb): out += [(x, int(aa), bb), (-x, int(aa), bb)]
        if len(out) >= 2*want: break
    out.sort(key=lambda z: max(map(abs, z))); return out
def primes_ok(n): return n != 0 and set(sp.factorint(abs(n))) <= {2, p}
def adj3(rows):
    Mx = sp.Matrix(rows); d = sp.expand(Mx.det()); A = Mx.adjugate(); return d, [[sp.expand(A[i, j]) for j in range(3)] for i in range(3)]
X0, X1, X2 = tang.X
def rac(t, cual):
    f = (lambda A, bb: q1(r, s, A, bb)) if cual == "A" else (lambda A, bb: q2(r, s, A, bb))
    Qe = t*X0**2 - (q1(r, s, X1, X2) if cual == "A" else q2(r, s, X1, X2))
    out = tang.tangents(Qe, B=20, PR=(2, p), want=6) + tangpts.tangents_pts(Qe, puntos_f(f, t), PR=(2, p), want=8)
    res, vistos = [], set()
    for o in out:
        T, S, R, c, D = tuple(o["T"]), tuple(o["S"]), tuple(o["R"]), o["c"], int(o["D"])
        if c not in KL or (T, S, R) in vistos: continue
        d, A = adj3([list(T), list(S), list(R)])
        if not primes_ok(int(d)): continue
        vistos.add((T, S, R))
        res.append(dict(kind=cual, T=T, S=S, R=R, c=c, D=D, det=int(d), adj=[[int(v) for v in row] for row in A]))
    return res
def gz(z): return (int(sp.re(z)), int(sp.im(z)))
def gauss(t):
    res = []
    for gt in gtan.gtangents(t, 1, 1, r, s, PR={2, p}, B=BG, want=8):
        c = gz(gt["c"])
        if c not in KGD: continue
        d, A = adj3([gt["T"], gt["S"], gt["R"]])
        res.append(dict(kind="G", T=[gz(z) for z in gt["T"]], S=[gz(z) for z in gt["S"]], R=[gz(z) for z in gt["R"]],
                        c=c, cx=KGD[c], D=int(gt["D"]), det=gz(d), adj=[[gz(v) for v in row] for row in A]))
    return res
out = dict(p=p, rp=rp, sp=sp_, r=r, s=s, P=P, cases={})
cierra = True
for t in (2, 2*p):
    tu = []
    for a in range(P):
        for b in range(P):
            if a % 2 == 0 and b % 2 == 0: continue
            Ms = [x for x in range(P) if (t*x*x - q1(r, s, a, b)) % P == 0]
            Es = [x for x in range(P) if (t*x*x - q2(r, s, a, b)) % P == 0]
            tu += [(a, b, m, e) for m in Ms for e in Es if m % 2 or e % 2]
    a, b, M, e = (np.array(z, dtype=np.int64) for z in zip(*tu))
    tg = rac(t, "A") + rac(t, "E") + gauss(t)
    allow = []
    for o in tg:
        if o["kind"] in "AE":
            V = M if o["kind"] == "A" else e
            T, S, R = ((o[k][0]*V + o[k][1]*a + o[k][2]*b) % P for k in ("T", "S", "R"))
            al = (T == 0) & (R == 0)
            for k in KL: al |= tab(k)[T] & tab(red(o["c"]*k))[S]
        else:
            def gl(L):
                re = L[0][0]*M + L[1][0]*e + L[2][0]*a - L[2][1]*b; im = L[0][1]*M + L[1][1]*e + L[2][1]*a + L[2][0]*b
                return (re % P), (im % P)
            (T0, T1), (S0, S1), (R0, R1) = gl(o["T"]), gl(o["S"]), gl(o["R"])
            al = (T0 == 0) & (T1 == 0) & (R0 == 0) & (R1 == 0)
            Ti, Si = T0*P + T1, S0*P + S1
            for x in CV: al |= gtab(kg(x))[Ti] & gtab(kg(redG(o["cx"], x)))[Si]
        allow.append(al)
    vivos = np.ones(len(a), bool); el = []
    while vivos.any() and len(el) < len(tg):
        m = max((i for i in range(len(tg)) if i not in el), key=lambda i: int((vivos & ~allow[i]).sum()))
        if not (vivos & ~allow[m]).any(): break
        el.append(m); vivos &= allow[m]
    n = int(vivos.sum()); cierra &= n == 0
    kinds = "".join(tg[i]["kind"] for i in el)
    print(f"p={p} t={t}: base {len(a)}, tangents A{sum(o['kind']=='A' for o in tg)} E{sum(o['kind']=='E' for o in tg)} G{sum(o['kind']=='G' for o in tg)}, chosen {kinds}, alive {n}", flush=True)
    out["cases"][str(t)] = [tg[i] for i in el]
json.dump(out, open(DATA + f"/d2p_{p}.json", "w"))
print(f"p={p}: {'CLOSED' if cierra else 'NOT CLOSED'}")
