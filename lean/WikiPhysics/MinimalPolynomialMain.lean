import Mathlib

/-!
# Minimal polynomial — פולינום מינימלי

There is no experimental input: everything is a theorem.

* `minpoly_dvd`, `minpoly_irreducible`, `minpoly_unique`: theorems 1 and 2 of the article and the practical criterion (from Mathlib).
* `sqrt_sum_root`, `sqrt_sum_mod_5`, `sqrt_sum_mod_7`, `sqrt_sum_mod_23`: x⁴ − 10x² + 1 at √2 + √3 and its factorizations modulo 5, 7, 23.
* `cube_root_two_no_rational_root`, `one_add_cube_root`, `inverse_formula`, `norm_relation`.
* `matrix_charpoly`: the determinant of multiplication by 1 + ∛2.
* `heptagon`, `pentagon`: the equations of 2cos(2π/7), 2cos(2π/5) from the vanishing sum of the roots of unity; `heptagon_no_rational_root`.
* `diag_matrix`, `nilpotent_matrix`.
-/

namespace WikiPhysics.MinimalPolynomialMain

open Polynomial

theorem minpoly_dvd {F K : Type*} [Field F] [Field K] [Algebra F K] (a : K) (f : F[X]) (h : aeval a f = 0) : minpoly F a ∣ f :=
  minpoly.dvd F a h

theorem minpoly_irreducible {F K : Type*} [Field F] [Field K] [Algebra F K] (a : K) (h : IsIntegral F a) : Irreducible (minpoly F a) :=
  minpoly.irreducible h

theorem minpoly_unique {F K : Type*} [Field F] [Field K] [Algebra F K] (a : K) (p : F[X]) (hi : Irreducible p) (hr : aeval a p = 0) (hm : p.Monic) :
    p = minpoly F a := minpoly.eq_of_irreducible_of_monic hi hr hm

theorem sqrt_sum_root : (Real.sqrt 2 + Real.sqrt 3) ^ 4 - 10 * (Real.sqrt 2 + Real.sqrt 3) ^ 2 + 1 = 0 := by
  have a : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have b : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : (Real.sqrt 2 + Real.sqrt 3) ^ 2 - 5 = 2 * (Real.sqrt 2 * Real.sqrt 3) := by linear_combination a + b
  have h2 : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 6 := by rw [mul_pow, a, b]; norm_num
  linear_combination ((Real.sqrt 2 + Real.sqrt 3) ^ 2 - 5 + 2 * (Real.sqrt 2 * Real.sqrt 3)) * h + 4 * h2

theorem sqrt_sum_mod_5 : ∀ x : ZMod 5, x ^ 4 - 10 * x ^ 2 + 1 = (x ^ 2 - 2) * (x ^ 2 + 2) := by decide
theorem sqrt_sum_mod_7 : ∀ x : ZMod 7, x ^ 4 - 10 * x ^ 2 + 1 = (x ^ 2 - x - 1) * (x ^ 2 + x - 1) := by decide
theorem sqrt_sum_mod_23 : ∀ x : ZMod 23, x ^ 4 - 10 * x ^ 2 + 1 = (x - 11) * (x - 2) * (x + 2) * (x + 11) := by decide

/-- the same factorizations as identities of integer polynomials up to multiples of 5, 7 and 23 -/
theorem factor_identities (x : ℤ) :
    x ^ 4 - 10 * x ^ 2 + 1 = (x ^ 2 - 2) * (x ^ 2 + 2) + 5 * (1 - 2 * x ^ 2) ∧
    x ^ 4 - 10 * x ^ 2 + 1 = (x ^ 2 - x - 1) * (x ^ 2 + x - 1) + 7 * (-x ^ 2) ∧
    x ^ 4 - 10 * x ^ 2 + 1 = (x - 11) * (x - 2) * (x + 2) * (x + 11) + 23 * (5 * x ^ 2 - 21) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem cube_root_two_no_rational_root : (1 : ℤ) ^ 3 ≠ 2 ∧ (-1 : ℤ) ^ 3 ≠ 2 ∧ (2 : ℤ) ^ 3 ≠ 2 ∧ (-2 : ℤ) ^ 3 ≠ 2 := by norm_num

theorem one_add_cube_root (t : ℝ) (h : t ^ 3 = 2) : (1 + t) ^ 3 - 3 * (1 + t) ^ 2 + 3 * (1 + t) - 3 = 0 := by linear_combination h

theorem inverse_formula (t : ℝ) (h : t ^ 3 = 2) : (1 + t) * ((1 - t + t ^ 2) / 3) = 1 := by linear_combination h / 3

theorem norm_relation (b : ℝ) (h : b ^ 3 - 3 * b ^ 2 + 3 * b - 3 = 0) : b ^ 3 = 3 * (b ^ 2 - b + 1) := by linarith

theorem matrix_charpoly (x : ℤ) : Matrix.det !![x - 1, 0, -2; -1, x - 1, 0; 0, -1, x - 1] = x ^ 3 - 3 * x ^ 2 + 3 * x - 3 := by
  rw [Matrix.det_fin_three]; simp; ring

/-- z is a seventh root of unity with inverse w and the sum of all seven powers is zero -/
theorem heptagon (z w : ℂ) (hw : z * w = 1) (hs : 1 + (z + w) + (z ^ 2 + w ^ 2) + (z ^ 3 + w ^ 3) = 0) :
    (z + w) ^ 3 + (z + w) ^ 2 - 2 * (z + w) - 1 = 0 := by linear_combination hs + (3 * (z + w) + 2) * hw

theorem pentagon (z w : ℂ) (hw : z * w = 1) (hs : 1 + (z + w) + (z ^ 2 + w ^ 2) = 0) : (z + w) ^ 2 + (z + w) - 1 = 0 := by
  linear_combination hs + 2 * hw

/-- the sum of the seven roots of unity vanishes -/
theorem roots_sum (z : ℂ) (h : z ^ 7 = 1) (h1 : z ≠ 1) : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 = 0 := by
  have : (z - 1) * (1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h2 | h2
  · exact absurd (sub_eq_zero.mp h2) h1
  · exact h2

theorem heptagon_no_rational_root : (1 : ℤ) ^ 3 + 1 ^ 2 - 2 * 1 - 1 ≠ 0 ∧ (-1 : ℤ) ^ 3 + (-1) ^ 2 - 2 * (-1) - 1 ≠ 0 := by norm_num

theorem sqrt_two_from_sum : ((Real.sqrt 2 + Real.sqrt 3) ^ 3 - 9 * (Real.sqrt 2 + Real.sqrt 3)) / 2 = Real.sqrt 2 := by
  have a : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have b : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((Real.sqrt 2 + 3 * Real.sqrt 3) * a + (3 * Real.sqrt 2 + Real.sqrt 3) * b) / 2

theorem two_plus_sqrt_five : (2 + Real.sqrt 5) ^ 2 - 4 * (2 + Real.sqrt 5) - 1 = 0 := by
  have a : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination a

/-- the tenth Lucas number from φ + ψ = 1, φψ = −1 -/
theorem lucas_ten (p q : ℝ) (h1 : p ^ 2 = p + 1) (h2 : q ^ 2 = q + 1) (s : p + q = 1) : p ^ 10 + q ^ 10 = 123 := by
  have f : ∀ x : ℝ, x ^ 2 = x + 1 → x ^ 10 = 55 * x + 34 := by
    intro x h
    have h4 : x ^ 4 = 3 * x + 2 := by linear_combination (x ^ 2 + x + 2) * h
    have h8 : x ^ 8 = 21 * x + 13 := by linear_combination (x ^ 4 + 3 * x + 2) * h4 + 9 * h
    linear_combination x ^ 2 * h8 + (21 * x + 34) * h
  rw [f p h1, f q h2]; linear_combination 55 * s

theorem f4_irreducible : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide

theorem golden_integer (p : ℝ) (h : p = (1 + Real.sqrt 5) / 2) : p ^ 2 - p - 1 = 0 := by
  have a : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [h]; linear_combination a / 4

theorem diag_matrix : (!![1, 0, 0; 0, 1, 0; 0, 0, 2] - 1 : Matrix (Fin 3) (Fin 3) ℤ) * (!![1, 0, 0; 0, 1, 0; 0, 0, 2] - 2) = 0 := by decide

theorem nilpotent_matrix : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 0, 0] = 0 ∧ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 := by decide

end WikiPhysics.MinimalPolynomialMain
