# Writes Class226.lean.in: the check modulo 64 of the class d = 226 and its soundness. Data in data226.py, header in Class226.head.lean.in.
import sympy as sp
import sys, os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import gen_second_descent as gsd
from data226 import *
M, e, a, b = sp.symbols('M e a b')
def q1s(A, B): return 15*(A*A-B*B) - 2*A*B
def q2s(A, B): return (A*A-B*B) + 30*A*B
def evs(F): return F[0]*M + F[1]*e + F[2]*a + F[3]*b
def res_(F): return F[0]*M + F[2]*e + F[4]*a - F[5]*b
def ims_(F): return F[1]*M + F[3]*e + F[5]*a + F[4]*b
# --- comprobar identidades (convenciones de Lean) antes de escribir ---
for t, c in CASES.items():
    QA, QE = t*M*M - q1s(a, b), t*e*e - q2s(a, b)
    Q = QA if t == 2 else QE
    assert sp.expand(c["DR"]*Q - (evs(c["FT"])*evs(c["FS"]) - c["cR"]*evs(c["FR"])**2)) == 0
    Tr, Ti, Sr, Si, Rr, Ri = res_(c["GT"]), ims_(c["GT"]), res_(c["GS"]), ims_(c["GS"]), res_(c["GR"]), ims_(c["GR"])
    (Dr, Di), (cr, ci) = c["DG"], c["cG"]
    X, Y = Rr*Rr - Ri*Ri, 2*Rr*Ri
    assert sp.expand(Dr*QA - Di*QE - ((Tr*Sr - Ti*Si) - (cr*X - ci*Y))) == 0
    assert sp.expand(Dr*QE + Di*QA - ((Tr*Si + Ti*Sr) - (cr*Y + ci*X))) == 0
print("identidades ok")
def rf(F): return "⟨" + ", ".join(str(x) for x in F) + "⟩"
def pz(k): return f"({k[0]}, {k[1]})"
out = [open("Class226.head.lean.in", encoding="utf-8").read()]
out.append("\n/-! ## Data (written by `gen226.py`) -/\n")
for t, c in CASES.items():
    out.append(f"def c226_FT{t} : c226_RForm := {rf(c['FT'])}\ndef c226_FS{t} : c226_RForm := {rf(c['FS'])}\n"
               f"def c226_FR{t} : c226_RForm := {rf(c['FR'])}\n"
               f"def c226_GT{t} : c226_GForm := {rf(c['GT'])}\ndef c226_GS{t} : c226_GForm := {rf(c['GS'])}\n"
               f"def c226_GR{t} : c226_GForm := {rf(c['GR'])}\n")
    kr, kg = KKR(t), KKG(t)
    out.append(f"def c226_KKR{t} : List (Int × Int × Nat × Nat) :=\n  [" +
               ", ".join(f"({x[0]}, {x[1]}, {x[2]}, {x[3]})" for x in kr) + "]\n")
    out.append(f"def c226_KKG{t} : List ((Int × Int) × (Int × Int) × Nat × Nat) :=\n  [" +
               ", ".join(f"({pz(x[0])}, {pz(x[1])}, {x[2]}, {x[3]})" for x in kg) + "]\n")
    out.append(f"/-- The pairs `(κ, red(c·κ))` of the rational cone, `c = {c['cR']}`. -/\n"
               f"def c226_KRL{t} : List (Int × Int) := [" + ", ".join(f"({x[0]}, {x[1]})" for x in kr) + "]\n")
    out.append(f"/-- The pairs `(κ, red(c·κ))` of the Gaussian cone, `c = {c['cG'][0]} + {c['cG'][1]}·i`. -/\n"
               f"def c226_KGL{t} : List ((Int × Int) × (Int × Int)) := [" +
               ", ".join(f"({pz(x[0])}, {pz(x[1])})" for x in kg) + "]\n")
    out.append(f"theorem c226_KRL{t}_eq : c226_KRL{t} = c226_KKR{t}.map (fun q => (q.1, q.2.1)) := by decide +kernel\n"
               f"theorem c226_KGL{t}_eq : c226_KGL{t} = c226_KKG{t}.map (fun q => (q.1, q.2.1)) := by decide +kernel\n"
               f"theorem c226_kmOk_{t} : c226_kmOk c226_KKR{t} = true := by decide +kernel\n"
               f"theorem c226_kgOk_{t} : c226_kgOk c226_KKG{t} = true := by decide +kernel\n"
               f"def c226_KM{t} : List (Nat × Nat) := c226_KKR{t}.map (fun q => (q.2.2.1, q.2.2.2))\n"
               f"def c226_KG{t} : List (Nat × Nat) := c226_KKG{t}.map (fun q => (q.2.2.1, q.2.2.2))\n")
    out.append(f"/-- The check for `t = {t}`, one residue `a` at a time. -/\n"
               f"def c226_f{t} : Nat → Bool :=\n  c226_checkA {t} c226_FT{t} c226_FS{t} c226_GT{t} c226_GS{t} c226_KM{t} c226_KG{t}\n")
    for av in range(64):
        out.append(f"theorem c226_chk{t}_{av} : c226_f{t} {av} = true := by decide +kernel\n")
    # `k` and `f` are given, so that the elaborator never has to unfold the check to find them.
    chain = f"(rfl : allBelow 0 c226_f{t} = true)"
    for av in range(64):
        chain = f"c226_allBelow_succ (k := {av}) (f := c226_f{t}) c226_chk{t}_{av}\n    ({chain})"
    out.append(f"theorem c226_check_{t} : c226_check {t} c226_FT{t} c226_FS{t} c226_GT{t} c226_GS{t}\n"
               f"    (c226_KKR{t}.map (fun q => (q.2.2.1, q.2.2.2)))\n"
               f"    (c226_KKG{t}.map (fun q => (q.2.2.1, q.2.2.2))) = true :=\n  {chain}\n")
# --- identidades ---
out.append("\n/-! ## The identities `D·Q = T·S − c·R²` -/\n")
for t, c in CASES.items():
    nm = "A" if t == 2 else "E"
    Q = f"{t} * M * M - q1 15 1 a b" if t == 2 else f"{t} * e * e - q2 15 1 a b"
    qn = "q1" if t == 2 else "q2"
    unf = f"c226_FT{t}, c226_FS{t}, c226_FR{t}, c226_RForm.ev, {qn}"
    out.append(f"theorem c226_id{nm}{t} (M e a b : Int) : {c['DR']} * ({Q}) =\n"
               f"    c226_FT{t}.ev M e a b * c226_FS{t}.ev M e a b - ({c['cR']}) * (c226_FR{t}.ev M e a b * c226_FR{t}.ev M e a b) := by\n"
               f"  simp only [{unf}]; ring\n")
    (Dr, Di), (cr, ci) = c["DG"], c["cG"]
    unf = f"c226_GT{t}, c226_GS{t}, c226_GR{t}, c226_GForm.re, c226_GForm.im, q1, q2"
    T, S, R = f"c226_GT{t}", f"c226_GS{t}", f"c226_GR{t}"
    Rr, Ri = f"{R}.re M e a b", f"{R}.im M e a b"
    X, Y = f"({Rr} * {Rr} - {Ri} * {Ri})", f"(2 * {Rr} * {Ri})"
    out.append(f"theorem c226_idG{t}re (M e a b : Int) :\n"
               f"    {Dr} * ({t} * M * M - q1 15 1 a b) - ({Di}) * ({t} * e * e - q2 15 1 a b) =\n"
               f"      ({T}.re M e a b * {S}.re M e a b - {T}.im M e a b * {S}.im M e a b) -\n"
               f"        (({cr}) * {X} - ({ci}) * {Y}) := by\n  simp only [{unf}]; ring\n")
    out.append(f"theorem c226_idG{t}im (M e a b : Int) :\n"
               f"    {Dr} * ({t} * e * e - q2 15 1 a b) + ({Di}) * ({t} * M * M - q1 15 1 a b) =\n"
               f"      ({T}.re M e a b * {S}.im M e a b + {T}.im M e a b * {S}.re M e a b) -\n"
               f"        (({cr}) * {Y} + ({ci}) * {X}) := by\n  simp only [{unf}]; ring\n")
# --- degenerados ---
out.append("""
/-! ## The degenerate cases `T = 0` -/

theorem c226_even_of_coprime {x y : ℤ} (h : IsCoprime x y) : ¬((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) :=
  not_both_dvd Nat.prime_two h

theorem c226_degA2 {a b M e : Int} (hab : IsCoprime a b) (h1 : 2 * M * M = q1 15 1 a b)
    (h2 : 2 * e * e = q2 15 1 a b) (hT : c226_FT2.ev M e a b = 0) : False := by
  have hid := c226_idA2 M e a b
  rw [hT] at hid
  have hR : c226_FR2.ev M e a b * c226_FR2.ev M e a b = 0 := by linarith
  have hR0 := mul_self_eq_zero.mp hR
  simp only [c226_FR2, c226_RForm.ev] at hR0
  have hb : b = -a := by omega
  rw [hb] at h2
  unfold q2 at h2
  have ha : a * a = 0 := by nlinarith [mul_self_nonneg e, mul_self_nonneg a]
  have ha0 := mul_self_eq_zero.mp ha
  have hb0 : b = 0 := by omega
  rw [ha0, hb0] at hab
  exact not_isCoprime_zero_zero hab

theorem c226_degE226 {a b M e : Int} (hMe : IsCoprime M e) (h1 : 226 * M * M = q1 15 1 a b)
    (h2 : 226 * e * e = q2 15 1 a b) (hT : c226_FT226.ev M e a b = 0) : False := by
  have hid := c226_idE226 M e a b
  rw [hT] at hid
  have hR : c226_FR226.ev M e a b * c226_FR226.ev M e a b = 0 := by linarith
  have hR0 := mul_self_eq_zero.mp hR
  simp only [c226_FR226, c226_FT226, c226_RForm.ev] at hR0 hT
  have hb : b = 15 * a := by omega
  have he : e = -a := by omega
  rw [hb] at h1
  unfold q1 at h1
  have hM : M * M = 0 := by nlinarith [mul_self_nonneg M, mul_self_nonneg a]
  have ha : a * a = 0 := by nlinarith [mul_self_nonneg M, mul_self_nonneg a]
  have hM0 := mul_self_eq_zero.mp hM
  have ha0 := mul_self_eq_zero.mp ha
  have he0 : e = 0 := by omega
  rw [hM0, he0] at hMe
  exact not_isCoprime_zero_zero hMe
""")
for t in (2, 226):
    out.append(f"""
theorem c226_degG{t} {{a b M e : Int}} (hab : IsCoprime a b) (h1 : {t} * M * M = q1 15 1 a b)
    (h2 : {t} * e * e = q2 15 1 a b)
    (hT : c226_GT{t}.re M e a b = 0 ∧ c226_GT{t}.im M e a b = 0) : False := by
  obtain ⟨hTr, hTi⟩ := hT
  have hre := c226_idG{t}re M e a b
  have him := c226_idG{t}im M e a b
  rw [hTr, hTi] at hre him
  have h3 : c226_GR{t}.re M e a b * c226_GR{t}.re M e a b -
      c226_GR{t}.im M e a b * c226_GR{t}.im M e a b = 0 := by linarith
  have h4 : c226_GR{t}.re M e a b * c226_GR{t}.im M e a b = 0 := by linarith
  have hR : c226_GR{t}.re M e a b = 0 ∧ c226_GR{t}.im M e a b = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · rw [h] at h3
      exact ⟨h, mul_self_eq_zero.mp (by linarith)⟩
    · rw [h] at h3
      exact ⟨mul_self_eq_zero.mp (by linarith), h⟩
  obtain ⟨hRr, hRi⟩ := hR
  simp only [c226_GT{t}, c226_GR{t}, c226_GForm.re, c226_GForm.im] at hTr hTi hRr hRi
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb
  exact not_isCoprime_zero_zero hab
""")
# --- reduccion de los casos (G,t) ---
texts, uses = [], []
LIVE = {2, -2, 226, -226}
for t0 in (1, 2, 4, 113, 226, 452):
    for t in (t0, -t0):
        if t in LIVE:
            br = "Or.inl" if abs(t) == 2 else "Or.inr"
            if t > 0:
                uses.append(f"  · exact ⟨a, b, hab, {br} ⟨(by linear_combination h1), (by linear_combination h2)⟩⟩")
            else:
                uses.append(f"  · exact ⟨b, -a, hab.symm.neg_right, {br} ⟨(by rw [c226_q1_rot]; linear_combination -h1),\n"
                            f"      (by rw [c226_q2_rot]; linear_combination -h2)⟩⟩")
        else:
            name, p, text = gsd.case(113, 226, 15, 1, 1, 1, t)
            texts.append(text.replace("theorem case_", "theorem c226_case_"))
            uses.append(f"  · exact (c226_case_{name[5:]} a b M e (not_both_dvd (p := {p}) (by norm_num) hab)\n"
                        f"      (not_both_dvd (p := {p}) (by norm_num) hMe) (by linear_combination h1)\n"
                        f"      (by linear_combination h2)).elim")
out.append("\n/-! ## From the cases `(G, t)` of `reduce` to `t ∈ {2, 226}` -/\n")
out.append("".join(texts))
out.append("""
theorem c226_reduce {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 226 * (M * M * (M * M)) + 226 * (1 * 1) * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((2 * M * M = q1 15 1 a b ∧ 2 * e * e = q2 15 1 a b) ∨
       (226 * M * M = q1 15 1 a b ∧ 226 * e * e = q2 15 1 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 15) (s := 1) (m := 1) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 1) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 452)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 1 = {1} from by decide +kernel] at hGd
  rw [show Nat.divisors 452 = {1, 2, 4, 113, 226, 452} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rw [hGd] at hGe
  push_cast at hGe
  subst hGe
  rcases htd' with hy | hy | hy | hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
""")
out.append("\n".join(uses) + "\n")
# --- ensamblaje ---
br = {}
for t in (2, 226):
    nm = "A" if t == 2 else "E"
    deg = f"c226_deg{nm}{t} hab h1 h2 hT" if t == 2 else f"c226_degE226 hMe h1 h2 hT"
    br[t] = f"""    by_cases hT : c226_FT{t}.ev M e a b = 0
    · exact {deg}
    by_cases hTG : c226_GT{t}.re M e a b = 0 ∧ c226_GT{t}.im M e a b = 0
    · exact c226_degG{t} hab h1 h2 hTG
    obtain ⟨κ, ρ, u, v, hm, hTu, hSv⟩ := h{nm}{t} a b M e hab hMe h1 h2 hT
    obtain ⟨κg, ρg, x, y, z, w, hmg, h3, h4, h5, h6⟩ := hG{t} a b M e hab hMe h1 h2 hTG
    rw [c226_KRL{t}_eq, List.mem_map] at hm
    obtain ⟨⟨κ', ρ', m1, m2⟩, hq, hq'⟩ := hm
    simp only [Prod.mk.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [c226_KGL{t}_eq, List.mem_map] at hmg
    obtain ⟨⟨κg', ρg', n1, n2⟩, hqg, hqg'⟩ := hmg
    simp only [Prod.mk.injEq] at hqg'
    obtain ⟨rfl, rfl⟩ := hqg'
    have hk := c226_km_of_ok c226_kmOk_{t} hq hTu hSv
    have hg := c226_kg_of_ok c226_kgOk_{t} hqg h3 h4 h5 h6
    exact c226_no_tuple c226_check_{t} hab2 hMe2 h1 h2
      ⟨(m1, m2), List.mem_map.mpr ⟨_, hq, rfl⟩, hk.1, hk.2⟩
      ⟨(n1, n2), List.mem_map.mpr ⟨_, hqg, rfl⟩, hg.1, hg.2⟩"""
out.append(f"""
/-! ## Assembly -/

/-- **The class `d = 226`**, given the class lemma for the four cones (hypotheses). -/
theorem c226_class (hA2 : c226_HypR 2 c226_FT2 c226_FS2 c226_KRL2)
    (hG2 : c226_HypG 2 c226_GT2 c226_GS2 c226_KGL2)
    (hE226 : c226_HypR 226 c226_FT226 c226_FS226 c226_KRL226)
    (hG226 : c226_HypG 226 c226_GT226 c226_GS226 c226_KGL226) :
    ∀ M e N : Int, IsCoprime M e →
      N * N = 226 * (M * M * (M * M)) + 226 * (1 * 1) * (e * e * (e * e)) → False := by
  intro M e N hMe hN
  obtain ⟨a, b, hab, hcase⟩ := c226_reduce hMe hN
  have hab2 := c226_even_of_coprime hab
  have hMe2 := c226_even_of_coprime hMe
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · {br[2][4:]}
  · {br[226][4:]}

#print axioms c226_class

end CongruentNumberCurves.RankV2.Class113
""")
open("Class226.lean.in", "w", encoding="utf-8", newline="\n").write("".join(out))
print("ok")
