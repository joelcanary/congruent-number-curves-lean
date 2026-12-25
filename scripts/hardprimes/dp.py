"""Class d = p: finds the tangents and runs the exact check that Lean repeats (CheckDp); writes data/dp_<p>.json.
Residues (a,b,M,e) mod P: (a,b), (M,e) not both even; t M^2 = q1(r,s,a,b); 2t e^2 = q2(r,s,a,b);
for each tangent (T,S,R,c): [some k in KL: T in k·□ and S in red(c k)·□] or [T = 0 and R = 0] (degenerate case);
cover: some (t1, delta) with (t1(M+e), t1 e) in the image of (q1,q2)(delta) on pairs not both even.
Greedy choice of tangents. Usage: python dp.py p [P=32]"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.normpath(os.path.join(HERE, "..", "..")); DATA = os.path.join(HERE, "data")
import sys, json, numpy as np, sympy as sp
sys.path.insert(0, HERE)
import tang, tangpts
from puntos import puntos
from math import gcd
p = int(sys.argv[1]); P = int(sys.argv[2]) if len(sys.argv) > 2 else 32
def rep(n):
    for r in range(1, int(n**.5) + 1):
        s2 = n - r*r; s = int(round(s2**.5))
        if s*s == s2 and s > 0 and r % 2 == 1 and s % 2 == 0: return (r, s)
r, s = rep(p)
DELTA = {1: (1, 0), 2: (1, 1), p: (r, s), 2*p: (r + s, s - r)}
def q1(r, s, a, b): return r*(a*a-b*b) - 2*s*a*b
def q2(r, s, a, b): return s*(a*a-b*b) + 2*r*a*b
KL = [1, -1, 2, -2, p, -p, 2*p, -2*p]
def sq(x): return (2 if x % 4 == 0 else 1) * (p if x % (p*p) == 0 else 1)
def red(x): return x // (sq(x)**2)
def sqfree_ok(c): return c != 0 and c in KL
def adj(T, S, R):
    Mx = sp.Matrix([T, S, R]); d = int(Mx.det()); A = Mx.adjugate()   # A·[T,S,R] = d·I → d·x_i = sum_j A[i,j]·F_j
    return d, [[int(A[i, j]) for j in range(3)] for i in range(3)]
def primes_ok(n): return n != 0 and set(sp.factorint(abs(n))) <= {2, p}
def tangentes(t):
    M, a, b = tang.X; Q = t*M**2 - q1(r, s, a, b)
    out = tang.tangents(Q, B=20, PR=(2, p), want=8)
    pts = puntos(p, r, s, t, B=4000, want=40); pts = [(-x[0], x[1], x[2]) for x in pts] + pts
    out += tangpts.tangents_pts(Q, pts, PR=(2, p), want=12)
    res, vistos = [], set()
    for o in out:
        T, S, R, c = tuple(o["T"]), tuple(o["S"]), tuple(o["R"]), o["c"]
        if not sqfree_ok(c) or (T, S, R) in vistos: continue
        # identity D·(t M^2 - q1) = T·S - c·R^2  (D > 0)
        TS = sum(x*y for x, y in zip(T, (M, a, b))) * sum(x*y for x, y in zip(S, (M, a, b))) - c*sum(x*y for x, y in zip(R, (M, a, b)))**2
        D = o["D"]; assert sp.expand(D*Q - TS) == 0
        d, A = adj(T, S, R)
        if not primes_ok(d): continue
        vistos.add((T, S, R)); res.append(dict(T=T, S=S, R=R, c=c, D=int(D), det=d, adj=A))
    return res
Rg = np.arange(P)
a, b, M, e = (x.ravel() for x in np.meshgrid(Rg, Rg, Rg, Rg, indexing="ij"))
base = ((a % 2) | (b % 2)).astype(bool) & ((M % 2) | (e % 2)).astype(bool)
def tab(k): t = np.zeros(P, bool); t[np.unique(k * Rg * Rg % P)] = True; return t
def divs(n): return [d for d in range(1, n + 1) if n % d == 0]
# cover
x = np.arange(P); X, Y = np.meshgrid(x, x, indexing="ij"); par = ((X % 2) | (Y % 2)).astype(bool)
cov = np.zeros(len(a), bool); LL = []
for delta in (1, 2, p, 2*p):
    rd, sd = DELTA[delta]
    L = np.zeros((P, P), bool); L[(q1(rd, sd, X, Y) % P)[par], (q2(rd, sd, X, Y) % P)[par]] = True
    for t0 in divs(2*delta):
        for t1 in (t0, -t0):
            LL.append((t1, rd, sd)); cov |= L[(t1*(M + e)) % P, (t1*e) % P]
out = dict(p=p, r=r, s=s, P=P, cases={})
ok_total = True
for t in (-1, -p):
    tg = tangentes(t)
    ok = base & ((t*M*M - q1(r, s, a, b)) % P == 0) & ((2*t*e*e - q2(r, s, a, b)) % P == 0) & cov
    allow = []
    for o in tg:
        T, S, R, c = o["T"], o["S"], o["R"], o["c"]
        Tv = (T[0]*M + T[1]*a + T[2]*b) % P; Sv = (S[0]*M + S[1]*a + S[2]*b) % P; Rv = (R[0]*M + R[1]*a + R[2]*b) % P
        al = (Tv == 0) & (Rv == 0)
        for k in KL: al |= tab(k)[Tv] & tab(red(c*k))[Sv]
        allow.append(al)
    vivos = ok.copy(); elegidas = []
    while vivos.any() and len(elegidas) < len(tg):
        mejor = max((i for i in range(len(tg)) if i not in elegidas), key=lambda i: int((vivos & ~allow[i]).sum()))
        if not (vivos & ~allow[mejor]).any(): break
        elegidas.append(mejor); vivos &= allow[mejor]
    n = int(vivos.sum()); ok_total &= n == 0
    print(f"p={p} t={t}: {len(tg)} valid tangents, chosen {len(elegidas)}, residues alive {n}", flush=True)
    out["cases"][str(t)] = [tg[i] for i in elegidas]
out["LL"] = LL
json.dump(out, open(DATA + f"/dp_{p}.json", "w"))
print(f"p={p}: {'CLOSED' if ok_total else 'NOT CLOSED'}")
