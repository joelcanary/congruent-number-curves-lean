"""Small primitive integer points of the cone t M^2 = q1(r,s,a,b) (t = -p), by a numpy sieve over (a,b)."""
import numpy as np
from math import gcd, isqrt
def puntos(p, r, s, t, B=3000, want=60):
    out = []
    A = np.arange(-B, B + 1, dtype=np.int64)
    for bb in range(0, B + 1):
        q = r*(A*A - bb*bb) - 2*s*A*bb
        v = q // t
        m = (q % t == 0) & (v >= 0)
        for aa, vv in zip(A[m], v[m]):
            Mv = isqrt(int(vv))
            if Mv*Mv == vv and gcd(gcd(int(aa), bb), Mv) == 1 and (aa or bb):
                out.append((Mv, int(aa), bb))
        if len(out) >= want: break
    out.sort(key=lambda x: max(map(abs, x)))
    return out
