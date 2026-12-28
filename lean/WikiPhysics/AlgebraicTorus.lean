import Mathlib

/-!
# Algebraic torus — טורוס אלגברי

* `circle_closed`, `circle_split`: the group law of x² + y² = 1 and its identification with uv = 1 when i² = −1.
* `points_5`, `points_7`: 4 = 5 − 1 and 8 = 7 + 1 points; `generator_7`: (2,2) squares to (0,1).
* `parametrisation`, `rational_example`, `pell_closed`, `pell_powers`; `conjugation_root`: the torus of SL₂ acts by t²; `steinberg_count`.

Pure mathematics; no experimental axiom. **Not checked:** the anti-equivalence with Galois lattices, conjugacy of maximal tori, Steinberg's theorem in general.
-/

namespace WikiPhysics.AlgebraicTorus

theorem circle_closed {F : Type*} [CommRing F] (x y a b : F) (h1 : x ^ 2 + y ^ 2 = 1) (h2 : a ^ 2 + b ^ 2 = 1) :
    (x * a - y * b) ^ 2 + (x * b + y * a) ^ 2 = 1 := by
  linear_combination (a ^ 2 + b ^ 2) * h1 + h2

theorem circle_split {F : Type*} [CommRing F] (i x y a b : F) (hi : i ^ 2 = -1) :
    (x + i * y) * (x - i * y) = x ^ 2 + y ^ 2 ∧ (x + i * y) * (a + i * b) = (x * a - y * b) + i * (x * b + y * a) := by
  constructor
  · linear_combination -(y ^ 2) * hi
  · linear_combination y * b * hi

theorem points_5 : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.1 ^ 2 + p.2 ^ 2 = 1).card = 4 := by decide +kernel

theorem points_7 : (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => p.1 ^ 2 + p.2 ^ 2 = 1).card = 8 := by decide +kernel

theorem generator_7 : ((2 * 2 - 2 * 2 : ZMod 7), (2 * 2 + 2 * 2 : ZMod 7)) = (0, 1) := by decide

theorem parametrisation (t : ℚ) : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]
  ring

theorem rational_example : ((1 - (1 / 2) ^ 2) / (1 + (1 / 2) ^ 2) : ℚ) = 3 / 5 ∧ ((3 / 5) ^ 2 - (4 / 5) ^ 2 : ℚ) = -(7 / 25) ∧
    (2 * (3 / 5) * (4 / 5) : ℚ) = 24 / 25 := by norm_num

theorem pell_closed (x y a b : ℤ) (h1 : x ^ 2 - 2 * y ^ 2 = 1) (h2 : a ^ 2 - 2 * b ^ 2 = 1) :
    (x * a + 2 * (y * b)) ^ 2 - 2 * (x * b + y * a) ^ 2 = 1 := by
  linear_combination (a ^ 2 - 2 * b ^ 2) * h1 + h2

theorem pell_powers : (3 * 3 + 2 * (2 * 2) : ℤ) = 17 ∧ (3 * 2 + 2 * 3 : ℤ) = 12 ∧ (17 * 3 + 2 * (12 * 2) : ℤ) = 99 ∧ (17 * 2 + 12 * 3 : ℤ) = 70 ∧
    (99 ^ 2 - 2 * 70 ^ 2 : ℤ) = 1 := by norm_num

theorem conjugation_root (t a : ℚ) (ht : t ≠ 0) :
    !![t, 0; 0, t⁻¹] * !![1, a; 0, 1] * !![t⁻¹, 0; 0, t] = !![1, t ^ 2 * a; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht]
  ring

theorem steinberg_count (q : ℚ) : q * (q + 1) / 2 + q * (q - 1) / 2 = q ^ 2 := by ring

end WikiPhysics.AlgebraicTorus
