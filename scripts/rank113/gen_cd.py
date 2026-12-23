import json, sympy as sp
o=json.load(open("cones_out.json"))
def g(s):
    z=sp.expand(sp.sympify(s)); return int(sp.re(z)), int(sp.im(z))
names={"226 t=2":"226_t2","226 t=226":"226_t226","2 A (G=1,t=-1)":"2A","2 B (G=113,t=-1, M=113M')":"2B"}
out=["""import CongruentNumberCurves.RankV2.SecondDescent
import CongruentNumberCurves.RankV2.ExactRankShift
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Classes `d = 2` and `d = 226`: the hypothesis `hP` of `classZ` / `classG` for each cone

For a cone with tangent `T`, `S` and form `R` (linear in the variables), the adjugate gives `det·a` and
`det·b` (rational cones, variables `(X, a, b)` with `a, b` coprime) or `det·M` and `det·e` (gaussian
cones, variables `(M, e, L)` with `M, e` coprime integers and `L = a + b·i`) as combinations of `T`, `S`,
`R`. So a prime dividing `T`, `S` and `R` divides `det`, and `det ∣ 226^k`.
Data: `clases_2_226/certs.json`; identities `T·S − c·R² = D·Q` checked with sympy (`cd/cones.py`).
In case B of `d = 2` the variable `X` is `M′` (`M = 113·M′`).
-/

namespace CongruentNumberCurves.RankV2.Class113

/-- Rational cones: a prime dividing `T`, `S`, `R` is `2` or `113`. -/
theorem cd_genZ {a b T S R D : ℤ} (hab : IsCoprime a b) {k : ℕ} (hk : D ∣ 226 ^ k)
    (ha : ∃ x y z : ℤ, D * a = x * T + y * S + z * R)
    (hb : ∃ x y z : ℤ, D * b = x * T + y * S + z * R) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ T → (p : ℤ) ∣ S → (p : ℤ) ∣ R → p = 2 ∨ p = 113 := by
  intro p hp hT hS hR
  obtain ⟨x, y, z, hxa⟩ := ha
  obtain ⟨x', y', z', hxb⟩ := hb
  have h1 : (p : ℤ) ∣ D * a := hxa ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hT _)
    (dvd_mul_of_dvd_right hS _)) (dvd_mul_of_dvd_right hR _)
  have h2 : (p : ℤ) ∣ D * b := hxb ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hT _)
    (dvd_mul_of_dvd_right hS _)) (dvd_mul_of_dvd_right hR _)
  obtain ⟨u, v, huv⟩ := hab
  have hD : (p : ℤ) ∣ D := by
    have : D = u * (D * a) + v * (D * b) := by linear_combination (-D) * huv
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h226 : (p : ℤ) ∣ ((226 : ℕ) : ℤ) := by
    have := hpz.dvd_of_dvd_pow (hD.trans hk)
    exact_mod_cast this
  have hn : p ∣ 226 := Int.natCast_dvd_natCast.mp h226
  have hmem : p ∈ Nat.divisors 226 := Nat.mem_divisors.mpr ⟨hn, by norm_num⟩
  rw [show Nat.divisors 226 = {1, 2, 113, 226} from by decide +kernel] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact absurd hp Nat.not_prime_one
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hp (by norm_num)

/-- Gaussian cones: a prime dividing `T`, `S`, `R` divides `226`. -/
theorem cd_genG {M e : ℤ} (hMe : IsCoprime M e) {T S R D : GaussianInt}
    (hk : D ∣ (226 : GaussianInt) * 226)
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
  rcases hp.dvd_or_dvd (hD.trans hk) with h | h <;> exact h
"""]
def zlin(v, X):
    return f"{v[0]} * {X} + {v[1]} * a + {v[2]} * b"
def glin(v):
    p=[g(x) for x in v]
    return (f"(⟨{p[0][0]}, {p[0][1]}⟩ : GaussianInt) * M + (⟨{p[1][0]}, {p[1][1]}⟩ : GaussianInt) * e + "
            f"(⟨{p[2][0]}, {p[2][1]}⟩ : GaussianInt) * L")
def gc(s):
    r,i=g(s); return f"(⟨{r}, {i}⟩ : GaussianInt)"
for key,c in o.items():
    case,cone=key.split("|"); nm=names[case]; cn=cone[1]
    adj=c["adj"]
    if cone!="tG":
        X="M" if cone=="tA" else "e"
        k=c["k"]
        if k is None: k=14
        det=int(sp.sympify(c["det"])); w=226**k//det; assert det*w==226**k
        rowa=[int(sp.sympify(x)) for x in adj[1]]; rowb=[int(sp.sympify(x)) for x in adj[2]]
        out.append(f"""/-- `{case}`, cone {cn} (variables `({X}, a, b)`), det `{det}`. -/
theorem cd_hP_{nm}_{cn} {{{X} a b : ℤ}} (hab : IsCoprime a b) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ ({zlin(c['T'],X)}) → (p : ℤ) ∣ ({zlin(c['S'],X)}) →
      (p : ℤ) ∣ ({zlin(c['R'],X)}) → p = 2 ∨ p = 113 :=
  cd_genZ hab (D := {det}) (k := {k}) ⟨{w}, by norm_num⟩ ⟨{rowa[0]}, {rowa[1]}, {rowa[2]}, by ring⟩
    ⟨{rowb[0]}, {rowb[1]}, {rowb[2]}, by ring⟩
""")
    else:
        det=c["det"]; w=sp.expand(sp.Integer(226)**2/sp.sympify(det))
        rowM=adj[0]; rowe=adj[1]
        def tri(row): return ", ".join(gc(x) for x in row)
        out.append(f"""/-- `{case}`, gaussian cone (variables `(M, e, L)`), det `{det}`. -/
theorem cd_hP_{nm}_{cn} {{M e : ℤ}} {{L : GaussianInt}} (hMe : IsCoprime M e) :
    ∀ p : GaussianInt, Prime p → p ∣ ({glin(c['T'])}) →
      p ∣ ({glin(c['S'])}) →
      p ∣ ({glin(c['R'])}) → p ∣ (226 : GaussianInt) :=
  cd_genG hMe (D := {gc(det)}) ⟨{gc(w)}, by apply Zsqrtd.ext <;> simp⟩
    ⟨{tri(rowM)}, by apply Zsqrtd.ext <;> simp <;> ring⟩
    ⟨{tri(rowe)}, by apply Zsqrtd.ext <;> simp <;> ring⟩
""")
out.append("end CongruentNumberCurves.RankV2.Class113\n")
open("ConeDet.lean.in","w",encoding="utf-8").write("\n".join(out))
