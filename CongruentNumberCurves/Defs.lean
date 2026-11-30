/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
The points used come from the LMFDB congruent-number data of Randall L. Rathbun (CC BY-SA 4.0); the definition
`congruentNumber` is from google-deepmind/formal-conjectures (Apache License 2.0, see LICENSES/Apache-2.0.txt).
-/

module

public import Mathlib

/-!
# Definitions

The two definitions of `Challenge.lean`, word for word.
-/

@[expose] public section

open WeierstrassCurve

namespace CongruentNumberCurves

/-- The congruent-number curve `y² = x³ - n² x`. -/
abbrev E (n : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -n ^ 2, 0⟩

/-- A natural number `n` is congruent if there is a right triangle with rational sides `a`, `b`,
hypotenuse `c`, and area `ab/2 = n` (formal-conjectures' definition, copied verbatim; Apache License 2.0). -/
def congruentNumber (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b

end CongruentNumberCurves
