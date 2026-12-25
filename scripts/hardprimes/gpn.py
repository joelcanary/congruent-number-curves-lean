"""Points of the Gaussian cone t1·M² + i·t2·e² = (1+i)·L² with |coordinates| ≤ B (vectorized search)."""
import numpy as np
from math import isqrt
def points(t1, t2, B, want=40):
    r = np.arange(-B, B+1)
    MR, MI = [a.ravel() for a in np.meshgrid(r, r)]
    M2r, M2i = MR*MR - MI*MI, 2*MR*MI
    found = []
    for er in range(-B, B+1):
        for ei in range(-B, B+1):
            if er == 0 and ei == 0: continue
            e2r, e2i = er*er - ei*ei, 2*er*ei
            Lr = t1*M2r - t2*e2i; Li = t1*M2i + t2*e2r
            wr2, wi2 = Lr + Li, Li - Lr
            ok = (wr2 % 2 == 0)
            wr, wi = wr2//2, wi2//2
            n = wr*wr + wi*wi
            rn = np.floor(np.sqrt(n.astype(np.float64))).astype(np.int64)
            rn = np.where((rn+1)*(rn+1) == n, rn+1, rn)
            ok &= (rn*rn == n) & ((rn + wr) % 2 == 0)
            x2 = (rn + wr)//2; y2 = (rn - wr)//2
            ok &= (x2 >= 0) & (y2 >= 0)
            for k in np.nonzero(ok)[0]:
                xx, yy = isqrt(int(x2[k])), isqrt(int(y2[k]))
                if xx*xx != x2[k] or yy*yy != y2[k]: continue
                for sx, sy in ((xx, yy), (xx, -yy)):
                    if (sx*sx - sy*sy, 2*sx*sy) == (int(wr[k]), int(wi[k])):
                        found.append(((int(MR[k]), int(MI[k])), (er, ei), (sx, sy))); break
    found.sort(key=lambda q: sum(abs(c) for z in q for c in z))
    return found[:want]
