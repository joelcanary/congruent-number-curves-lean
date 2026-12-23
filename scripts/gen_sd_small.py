"""Write CongruentNumberCurves/RankV2/ExactRankSD.lean: rank 0 for prime n = 17, 73, 89, 97 (all 1 mod 8);
with --module and --divide, the same for other primes n = 1 mod 8 (version 6: ExactRankSD337 for 193, 233, 241, 281).

On E: y^2 = x^3 - n^2 x the image of the 2-isogeny is its 2-torsion, {1, -1, n, -n}, all four classes of
the columns -1, n. On E': y^2 = x^3 + 4n^2 x the local conditions leave {1, 2, n, 2n}; the classes 2, n, 2n
are excluded by the second descent of SecondDescent.lean (the conic X^2 + Y^2 = d Z^2 through (r, s)),
each case by a kernel check modulo a prime power. Only class 2 needs p^2 (5329, 7921, 9409), in the cases
G = n, t = +-1. With --divide these cases are written with no_points_div (SecondDescentDiv.lean): n divides M,
and after dividing by n the check is modulo n (for 193, ..., 281 the modulus p^2 would be up to 78961 and the
kernel check far too slow). The rank is 2 + 0 - 2 = 0. Nothing computed here is trusted: Lean checks every case
again.

usage: python3 gen_sd_small.py OUT.lean 17 73 89 97
       python3 gen_sd_small.py --module ExactRankSD337 --divide OUT.lean 193 233 241 281
"""
import sys
sys.path.insert(0, "scripts")
import gen_second_descent as g

LIM = 10000


def best_modulus(r, s, G, c1, c3, primes):
    best = None
    for p in primes:
        P, k = p, 1
        while P <= LIM:
            if g.no_solution(r, s, G, c1, c3, p, P):
                if best is None or P < best[0]:
                    best = (P, p, k)
                break
            P, k = P * p, k + 1
    assert best, (r, s, G, c1, c3)
    return best


g.best_modulus = best_modulus


def two_squares(d):
    for r in range(1, int(d ** .5) + 1):
        s2 = d - r * r
        s = int(round(s2 ** .5))
        if s * s == s2 and s > 0:
            return (r, s)


MODULE = "ExactRankSD"
DIVIDE = False
_case = g.case


def case(n, d, r, s, m, G, t):
    """With --divide, a case G = n, t = +-1 of the class d = 2 (m = n) is written with no_points_div, modulo n."""
    if not (DIVIDE and d == 2 and G == n and m == n and abs(t) == 1):
        return _case(n, d, r, s, m, G, t)
    p, c1, c3 = n, t * n, t
    assert g.no_solution(r, s, 1, c1, c3, p, p), (n, t)
    AU = g.mask((c1 * x * x) % p for x in range(p) if x % p)
    AZ = g.mask((c1 * x * x) % p for x in range(0, p, p))
    BA = g.mask((c3 * x * x) % p for x in range(p))
    BU = g.mask((c3 * x * x) % p for x in range(p) if x % p)
    name = f"case_{n}_{d}_G{G}_t{g.tname(t)}"
    pi = f"(({p} : Nat) : Int)"
    text = f"""
/-- n = {n}, d = {d}, G = {G}, t = {t}: {n} divides M, and after dividing by {n} there are no points modulo {n}. -/
theorem {name} (a b M e : Int) (hab : ¬({pi} ∣ a ∧ {pi} ∣ b))
    (hMe : ¬({pi} ∣ M ∧ {pi} ∣ e))
    (h1 : {g.paren(t)} * (M * M) = {G} * q1 {r} {s} a b) (h2 : {g.paren(t * m)} * (e * e) = {G} * q2 {r} {s} a b) : False :=
  no_points_div (p := {p}) (r := {r}) (s := {s}) (t := {t}) (AU := {AU}) (AZ := {AZ}) (BA := {BA}) (BU := {BU})
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) a b M e hab hMe
    (by push_cast; linear_combination h1) (by push_cast; linear_combination h2)
"""
    return name, p, text


g.case = case


def curve(n):
    texts = []
    for d in (2, n, 2 * n):
        g.DELTA[d] = two_squares(d)
        cases, theorem = g.quartic_class(n, d)
        texts.append("".join(cases) + theorem.replace("\n/-- **Class d", "\nset_option maxHeartbeats 1000000 in\n/-- **Class d", 1).replace("rcases hGd with hx <;> rw [hx] at hGe", "rw [hGd] at hGe"))
    N = 2 * n
    q = lambda d, m, p: f"""  have h{d} : rationalSquareClass {d} ∉ twoIsogenyImage 0 (4 * ({n} : ℚ) ^ 2) := by
    have := not_mem_of_quartic (n := {n}) (d := {d}) (m := {m}) (by norm_num) (by norm_num)
      (by exact_mod_cast class_ne_one (m := {d}) (p := {p}) (by norm_num) (by decide) (by norm_num))
      (fun M e N hMe h => class_{n}_{d} M e N hMe (by linear_combination h))
    exact_mod_cast this
"""
    texts.append(f"""
theorem primes_{n} : ∀ p ∈ [2, {n}], p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

/-- On `E'` the image is `{{1}}`. -/
theorem image_eq_{n} : twoIsogenyImage 0 (4 * ({n} : ℚ) ^ 2) = {{1}} := by
  have hb : (4 * ({n} : ℚ) ^ 2) = ((({N} : ℕ) : ℤ) ^ 2 : ℤ) := by norm_num
  have hneg : ∀ c : ℚ, c < 0 → rationalSquareClass c ∉ twoIsogenyImage 0 (4 * ({n} : ℚ) ^ 2) :=
    fun c hc => not_mem_of_neg (by norm_num) hc
{q(2, n, 2)}{q(n, 2, n)}{q(2 * n, 1, 2)}  apply Set.Subset.antisymm
  · intro q hq
    rw [hb] at hq
    obtain ⟨code, hc, rfl⟩ := image_mem_mask primes_{n} (by decide) (N := {N}) (by norm_num) hq
    rw [← hb] at hq
    norm_num at hc
    generalize twoIsogenyImage 0 (4 * ({n} : ℚ) ^ 2) = H' at hq hneg h2 h{n} h{2 * n}
    interval_cases code <;> norm_num [maskQ, columnsZ] at hq <;> first
      | (norm_num [maskQ, columnsZ]; done)
      | exact absurd hq h2 | exact absurd hq h{n} | exact absurd hq h{2 * n}
      | exact absurd hq (hneg _ (by norm_num))
  · rintro q rfl
    exact ⟨0, rfl⟩

theorem image_card_{n} : Nat.card (twoIsogenyImage 0 (4 * ({n} : ℚ) ^ 2)) = 2 ^ 0 := by
  rw [image_eq_{n}]
  simp

/-- `E_{n}` has rank 0. -/
theorem hasExactRank_E{n} : HasExactRank (twoTorsionModel 0 (-({n} : ℚ) ^ 2)) 0 := by
  have : (twoTorsionModel 0 (-({n} : ℚ) ^ 2)).IsElliptic :=
    model_isElliptic (by norm_num) (by norm_num)
  have cE := image_card_of_checkSide (b := -({n} : ℚ) ^ 2) (N := {n})
    (bZ := -(({n} * {n} : ℕ) : ℤ)) (by norm_num) (Or.inr (by norm_num))
    (P := [{n}]) (valid := validE {n} [{n}]) (fun hP r hv => validE_sound hP hv)
    (rows := [.charVal {n} false, .two])
    (gens := [⟨-{n}, 0, 1, 1, 3⟩, ⟨0, 0, 1, {n}, 1⟩])
    (by decide +kernel)
  refine hasExactRank_of_twoIsogeny_image_cardinalities 0 (-({n} : ℚ) ^ 2) 0 2 0 ⟨cE, ?_⟩ rfl
  have h1 : (-2 * (0 : ℚ)) = 0 := by ring
  have h2 : ((0 : ℚ) ^ 2 - 4 * -({n} : ℚ) ^ 2) = 4 * ({n} : ℚ) ^ 2 := by ring
  rw [h1, h2]
  exact image_card_{n}
""")
    final = f"""
theorem rank_E{n} : Module.rank ℤ (E ({n} : ℚ)).Point = 0 :=
  rank_E_eq_of_scale {n} 1 (by norm_num) (by norm_num) (by norm_num)
    {MODULE}.hasExactRank_E{n}
"""
    return "".join(texts), final


HEADER = """/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

{IMPORTS}
/-! # Rank 0 by a second descent: n = {NS}

Generated by `scripts/gen_sd_small.py`. For these primes (all `1 mod 8`) the local conditions leave the
classes `2, n, 2n` on `E' : y² = x³ + 4n²x`. Each is excluded by the second descent of `SecondDescent.lean`:
a point gives a point of `X² + Y² = d Z²`, parametrized from a fixed point `(r, s)`, and every case `(G, t)`
has no solution modulo a prime power{NOTE}. On `E` the image is the 2-torsion. So the
rank is 0.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.{MODULE}

open RankCertificates CongruentNumberCurves.RankV2 CongruentNumberCurves.RankV2.ExactRankSha
open CongruentNumberCurves.RankV2.SecondDescent
"""


def main():
    global MODULE, DIVIDE
    args = sys.argv[1:]
    while args and args[0].startswith("--"):
        if args[0] == "--module":
            MODULE, args = args[1], args[2:]
        elif args[0] == "--divide":
            DIVIDE, args = True, args[1:]
        else:
            raise SystemExit(f"unknown option {args[0]}")
    out, ns = args[0], [int(x) for x in args[1:]]
    bodies, finals = [], []
    for n in ns:
        b, f = curve(n)
        bodies.append(b)
        finals.append(f)
    imports = "public import CongruentNumberCurves.RankV2.ExactRankSha\n"
    note = " (`p²` for the class 2)"
    if DIVIDE:
        imports += "public import CongruentNumberCurves.RankV2.SecondDescentDiv\n"
        note = (" (in the cases `G = n` of the class 2, `n` divides `M`,\nand after dividing by `n` the check is"
                " modulo `n`: `SecondDescentDiv.lean`)")
    header = (HEADER.replace("{NS}", ", ".join(map(str, ns))).replace("{MODULE}", MODULE)
              .replace("{IMPORTS}", imports).replace("{NOTE}", note))
    text = (header + "".join(bodies) + f"\nend CongruentNumberCurves.RankV2.{MODULE}\n\n"
            + "namespace CongruentNumberCurves\n\nopen CongruentNumberCurves.RankV2\n" + "".join(finals)
            + "\nend CongruentNumberCurves\n")
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print("written", out, text.count("\ntheorem case_"), "cases")


if __name__ == "__main__":
    main()
