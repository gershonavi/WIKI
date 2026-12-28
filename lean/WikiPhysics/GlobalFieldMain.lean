import Mathlib

/-!
# Global field — שדה גלובלי

* `product_formula_example`, `product_formula_poly`: the sizes of 12/35 and of (t²+2)/t³ over F₅ multiply to 1.
* `geometric_zeta`: Σ qⁿ uⁿ = 1/(1 − qu) for |qu| < 1; `count_two`: Σ_{d∣n} d·N_d = 2ⁿ for n ≤ 8 with N = 2,1,2,3,6,9,18,30.
* `points_F5`: seven affine points on y² = x³ − x over F₅; `zeros_on_circle`: both roots of 1 + 2u + 5u² have |u|² = 1/5.
* `no_solution_mod_four`, `no_solution_mod_three`: the local obstructions to x² + y² = 3z².
* `wronskian`: the identity a b' − a' b = a c' − a' c for c = a + b (formal); `mason_count`: the degree count;
  `fermat_degree`: n·s < 3·s implies n < 3; `pythagorean_poly`; `units`: norms −1 in both worlds; `adele_example`.

Pure mathematics, so no experimental axiom. **Not proved here:** Ostrowski's theorem, the Artin–Whaples theorem, Hasse–Minkowski,
the Riemann hypothesis for curves in general, class field theory.
-/

namespace WikiPhysics.GlobalFieldMain

theorem product_formula_example : (12 / 35 : ℚ) * (1 / 4) * (1 / 3) * 5 * 7 = 1 := by norm_num

theorem product_formula_poly : (1 / 5 : ℚ) ^ 2 * 5 ^ 3 * (1 / 5) = 1 := by norm_num

theorem irreducible_mod_five : ∀ x : ZMod 5, x ^ 2 + 2 ≠ 0 := by decide

theorem geometric_zeta (q u : ℝ) (h : |q * u| < 1) : ∑' n : ℕ, q ^ n * u ^ n = (1 - q * u)⁻¹ := by
  have : (fun n : ℕ => q ^ n * u ^ n) = fun n => (q * u) ^ n := by funext n; rw [mul_pow]
  rw [this]; exact tsum_geometric_of_abs_lt_one h

def N : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 6
  | 6 => 9
  | 7 => 18
  | 8 => 30
  | _ => 0

theorem count_two : ∀ n ∈ Finset.Icc 1 8, ∑ d ∈ n.divisors, d * N d = 2 ^ n := by decide

theorem points_F5 : (Finset.univ.filter (fun z : ZMod 5 × ZMod 5 => z.2 ^ 2 = z.1 ^ 3 - z.1)).card = 7 := by decide

theorem zeros_on_circle (x y : ℝ) (hy : y ≠ 0) (h1 : 1 + 2 * x + 5 * (x ^ 2 - y ^ 2) = 0) (h2 : 2 * y + 10 * x * y = 0) :
    x ^ 2 + y ^ 2 = 1 / 5 := by
  have hx : x = -(1 / 5) := by
    have : y * (2 + 10 * x) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hy
    · linarith
  subst hx; linarith

theorem no_solution_mod_four : ∀ x y z : ZMod 4, x ^ 2 + y ^ 2 = 3 * z ^ 2 → (2 * x = 0 ∧ 2 * y = 0 ∧ 2 * z = 0) := by decide

theorem no_solution_mod_three : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide

open Polynomial in
theorem wronskian (a b : ℚ[X]) : a * derivative b - derivative a * b = a * derivative (a + b) - derivative a * (a + b) := by
  rw [derivative_add]; ring

theorem mason_count (a b c r w : ℤ) (h1 : a + b + c - r ≤ w) (h2 : w ≤ a + b - 1) : c < r := by omega

theorem fermat_degree (n f g h : ℕ) (h1 : n * f < f + g + h) (h2 : n * g < f + g + h) (h3 : n * h < f + g + h) : n < 3 := by
  by_contra hn
  push_neg at hn
  have e1 : 3 * f ≤ n * f := Nat.mul_le_mul_right f hn
  have e2 : 3 * g ≤ n * g := Nat.mul_le_mul_right g hn
  have e3 : 3 * h ≤ n * h := Nat.mul_le_mul_right h hn
  omega

open Polynomial in
theorem pythagorean_poly : (1 - X ^ 2) ^ 2 + (2 * X) ^ 2 = ((1 + X ^ 2) ^ 2 : ℚ[X]) := by ring

theorem units (t : ℤ) : (1 : ℤ) ^ 2 - 2 * 1 ^ 2 = -1 ∧ t ^ 2 - (t ^ 2 + 1) = -1 := by constructor <;> ring

theorem adele_example : (5 / 6 : ℚ) - 1 / 2 = 1 / 3 ∧ (5 / 6 : ℚ) - 1 / 3 = 1 / 2 := by norm_num

theorem count_F25 : (25 : ℤ) + 1 - ((-2) ^ 2 - 2 * 5) = 32 ∧ (5 : ℤ) + 1 - 8 = -2 := by norm_num

end WikiPhysics.GlobalFieldMain
