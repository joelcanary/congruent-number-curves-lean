# Data of the class d = 226 (shared by the feasibility test and gen226.py).
import itertools
P = 64
r, s = 15, 1
PR = [(1, 1), (7, 8), (7, -8)]
def gmul(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def gdiv(x, p):
    n = p[0]*p[0]+p[1]*p[1]; num = gmul(x, (p[0], -p[1]))
    if num[0] % n or num[1] % n: return None
    return (num[0]//n, num[1]//n)
def gred(x):
    ex = []
    for p in PR:
        k = 0
        while True:
            y = gdiv(x, p)
            if y is None: break
            x = y; k += 1
        ex.append(k)
    assert x in ((1, 0), (-1, 0), (0, 1), (0, -1))
    red = x
    for p, k in zip(PR, ex):
        if k % 2: red = gmul(red, p)
    return red
def zred(x):
    sg = -1 if x < 0 else 1; x = abs(x); red = 1
    for p in (2, 113):
        k = 0
        while x % p == 0: x //= p; k += 1
        if k % 2: red *= p
    assert x == 1
    return sg*red
KR = [1, -1, 2, -2, 113, -113, 226, -226]
KG = []
for u in ((1, 0), (0, 1), (-1, 0), (0, -1)):
    for ex in itertools.product((0, 1), repeat=3):
        k = u
        for p, x in zip(PR, ex):
            if x: k = gmul(k, p)
        KG.append(k)
def mask(vals):
    m = 0
    for v in vals: m |= 1 << v
    return m
def zmask(k): return mask(k*w*w % P for w in range(P))
def gmask(k):
    return mask(((k[0]*(x*x-y*y) - k[1]*(2*x*y)) % P) * P + (k[0]*(2*x*y) + k[1]*(x*x-y*y)) % P
                for x in range(P) for y in range(P))
# forms: rational (cM, ce, ca, cb); Gaussian (mr, mi, er, ei, lr, li)
CASES = {
  2:   dict(FT=(-1, 0, 8, 7), FS=(-2, 0, -16, -14), FR=(0, 0, -1, -1), cR=-113, DR=1,
            GT=(0, -3, 1, 4, -7, -8), GS=(-45, 3, 59, -19, 113, -113), GR=(1, 4, -3, 0, 0, 0), cG=(15, -1), DG=(113, 0)),
  226: dict(FT=(0, -1, -1, 0), FS=(0, -226, 226, 0), FR=(0, 0, -15, 1), cR=-1, DR=1,
            GT=(4, 1, -3, 0, 1, 0), GS=(59, 19, -45, -3, -15, -1), GR=(0, 3, -4, -1, 0, 0), cG=(1, -15), DG=(1, 0)),
}
def KKR(t): c = CASES[t]["cR"]; return [(k, zred(c*k), zmask(k), zmask(zred(c*k))) for k in KR]
def KKG(t): c = CASES[t]["cG"]; return [(k, gred(gmul(c, k)), gmask(k), gmask(gred(gmul(c, k)))) for k in KG]
