"""Writes HardPrimes/P<p>/ClassLemma.lean (square classes, cd_genZ, cd_genGk) for a prime p = r^2 + s^2 from the files
of 113. Usage: python gen_cl.py p"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.normpath(os.path.join(HERE, "..", "..")); DATA = os.path.join(HERE, "data")
import re, sys
p = int(sys.argv[1])
def rep(n):
    for r in range(1, int(n**.5) + 1):
        s2 = n - r*r; s = int(round(s2**.5))
        if s*s == s2 and s > 0 and r % 2 == 1 and s % 2 == 0: return (r, s)
r, s = rep(p)
SRC = REPO + "/CongruentNumberCurves/RankV2/Rank113/"
cl = open(SRC + "ClassLemma.lean").read()
cd = open(SRC + "ConeDet.lean").read()
# only the generic part of ConeDet (cd_genZ, cd_genG): up to the first cd_hP
cd_gen = cd[cd.index("/-- Rational cones"):cd.index("/-- `226 t=2`, cone A")]
GENK = """/-- Gaussian cones, `det ∣ 226 ^ k`: a prime dividing `T`, `S`, `R` divides `226`. -/
theorem cd_genGk {M e : ℤ} (hMe : IsCoprime M e) {T S R D : GaussianInt} {k : ℕ}
    (hk : D ∣ (226 : GaussianInt) ^ k)
    (hM : ∃ x y z : GaussianInt, D * M = x * T + y * S + z * R)
    (he : ∃ x y z : GaussianInt, D * e = x * T + y * S + z * R) :
    ∀ p : GaussianInt, Prime p → p ∣ T → p ∣ S → p ∣ R → p ∣ (226 : GaussianInt) := by
  intro p hp hT hS hR
  obtain ⟨x, y, z, hxM⟩ := hM
  obtain ⟨x', y', z', hxe⟩ := he
  have h1 : p ∣ D * M := hxM ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hT _)
    (dvd_mul_of_dvd_right hS _)) (dvd_mul_of_dvd_right hR _)
  have h2 : p ∣ D * e := hxe ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hT _)
    (dvd_mul_of_dvd_right hS _)) (dvd_mul_of_dvd_right hR _)
  obtain ⟨u, v, huv⟩ := hMe
  have huv' : (u : GaussianInt) * M + (v : GaussianInt) * e = 1 := by exact_mod_cast congrArg (Int.cast (R := GaussianInt)) huv
  have hD : p ∣ D := by
    have : D = (u : GaussianInt) * (D * M) + (v : GaussianInt) * (D * e) := by
      linear_combination (-D) * huv'
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  exact hp.dvd_of_dvd_pow (hD.trans hk)

"""
cl = cl.replace("\nend CongruentNumberCurves.RankV2.Class113", "\n/-! ## Primes of a cone -/\n\n" + cd_gen + GENK + "end CongruentNumberCurves.RankV2.Class113")
def sub(t):
    t = t.replace("CongruentNumberCurves.RankV2.Class113", f"CongruentNumberCurves.RankV2.HardPrimes.P{p}")
    t = t.replace("cl_prime_226", "cl_prime_2p").replace("cl_226", "cl_2p")
    t = t.replace("⟨15, -1⟩", f"⟨{r+s}, {r-s}⟩").replace("⟨1, -15⟩", f"⟨{s-r}, {-(r+s)}⟩")
    t = t.replace("⟨7, 8⟩", f"⟨{r}, {s}⟩").replace("⟨7, -8⟩", f"⟨{r}, {-s}⟩")
    t = t.replace("7 + 8i", f"{r} + {s}i").replace("7 − 8i", f"{r} − {s}i")
    t = re.sub(r"\b12769\b", str(p*p), t); t = re.sub(r"\b226\b", str(2*p), t); t = re.sub(r"\b113\b", str(p), t)
    return t
out = sub(cl)
# the divisors {1, 2, p, 2p} used by cd_genZ keep the same shape
import os
d = REPO + f"/CongruentNumberCurves/RankV2/HardPrimes/P{p}"; os.makedirs(d, exist_ok=True)
open(d + "/ClassLemma.lean", "w").write(out)
print(d + "/ClassLemma.lean", len(out.splitlines()), "lines")
