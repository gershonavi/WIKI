import Mathlib

/-!
# Polynomial — פולינום

* `remainder_theorem`, `factor_theorem`, `root_count`: division by x − a leaves f(a); a is a root iff x − a divides f; at most n roots.
* `fundamental_theorem`: a non-constant complex polynomial has a root (Mathlib).
* `vieta_cubic`, `horner`, `product_example`, `division_example`, `rational_roots`, `x4_plus_4`.
* `cardano_identity`: (u − v)³ + 3uv(u − v) = u³ − v³; `cardano_example`: with u = √3 + 1, v = √3 − 1 one gets x³ + 6x = 20, x = 2.
* `newton_steps`: the two steps of Newton's own example. `lagrange_example`; `sum_of_squares` for all n by induction.
* `double_root`: a double root of f is a root of f′; `chebyshev_three`; `same_function`: x³ − x vanishes everywhere modulo 3.

Pure mathematics, so no experimental axiom. **Not proved here:** Weierstrass's approximation theorem, the Abel–Ruffini theorem, Wilkinson's
example (computed numerically only).
-/

namespace WikiPhysics.PolynomialMain

open Polynomial

theorem remainder_theorem (f : ℚ[X]) (a : ℚ) : f %ₘ (X - C a) = C (f.eval a) := modByMonic_X_sub_C_eq_C_eval f a

theorem factor_theorem (f : ℚ[X]) (a : ℚ) : (X - C a) ∣ f ↔ f.eval a = 0 := dvd_iff_isRoot

theorem root_count (f : ℚ[X]) : Multiset.card f.roots ≤ f.natDegree := card_roots' f

theorem fundamental_theorem (f : ℂ[X]) (h : 0 < f.degree) : ∃ z, f.eval z = 0 := Complex.exists_root h

theorem product_example (x : ℚ) : (x ^ 2 + 3 * x - 1) * (2 * x + 5) = 2 * x ^ 3 + 11 * x ^ 2 + 13 * x - 5 := by ring

theorem horner (x : ℚ) : 2 * x ^ 3 + 11 * x ^ 2 + 13 * x - 5 = ((2 * x + 11) * x + 13) * x - 5 := by ring

theorem horner_value : (((2 * 3 + 11) * 3 + 13) * 3 - 5 : ℚ) = 187 := by norm_num

theorem division_example (x : ℚ) : x ^ 3 - 2 * x ^ 2 + 4 = (x - 3) * (x ^ 2 + x + 3) + 13 := by ring

theorem same_function : ∀ x : ZMod 3, x ^ 3 - x = 0 := by decide

theorem x4_plus_4 (x : ℚ) : x ^ 4 + 4 = (x ^ 2 + 2 * x + 2) * (x ^ 2 - 2 * x + 2) := by ring

theorem vieta_cubic (x r s t : ℚ) :
    (x - r) * (x - s) * (x - t) = x ^ 3 - (r + s + t) * x ^ 2 + (r * s + s * t + t * r) * x - r * s * t := by ring

theorem vieta_squares (r s : ℝ) (h1 : r + s = 7) (h2 : r * s = 5) : r ^ 2 + s ^ 2 = 39 := by
  linear_combination (r + s + 7) * h1 - 2 * h2

theorem rational_roots (x : ℚ) : 2 * x ^ 3 - 3 * x ^ 2 - 3 * x + 2 = 2 * (x + 1) * (x - 2) * (x - 1 / 2) := by ring

theorem cardano_identity (u v : ℝ) : (u - v) ^ 3 + 3 * (u * v) * (u - v) = u ^ 3 - v ^ 3 := by ring

theorem cardano_example : (Real.sqrt 3 + 1) ^ 3 = 10 + 6 * Real.sqrt 3 ∧ (Real.sqrt 3 - 1) ^ 3 = 6 * Real.sqrt 3 - 10 ∧
    3 * ((Real.sqrt 3 + 1) * (Real.sqrt 3 - 1)) = 6 ∧ (2 : ℝ) ^ 3 + 6 * 2 = 20 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · linear_combination (Real.sqrt 3 + 3) * h
  · linear_combination (Real.sqrt 3 - 3) * h
  · linear_combination 3 * h

theorem newton_steps : (2 : ℚ) - (2 ^ 3 - 2 * 2 - 5) / (3 * 2 ^ 2 - 2) = 21 / 10 ∧
    |(21 / 10 : ℚ) - ((21 / 10) ^ 3 - 2 * (21 / 10) - 5) / (3 * (21 / 10) ^ 2 - 2) - 209457 / 100000| < 1 / 100000 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem newton_root_bracket : (2.09455 : ℝ) ^ 3 - 2 * 2.09455 - 5 < 0 ∧ 0 < (2.09456 : ℝ) ^ 3 - 2 * 2.09456 - 5 := by
  constructor <;> norm_num

theorem lagrange_example (x : ℚ) :
    1 * ((x - 1) * (x - 2) / 2) + 3 * (x * (x - 2) / (-1)) + 2 * (x * (x - 1) / 2) = -(3 / 2) * x ^ 2 + 7 / 2 * x + 1 := by ring

theorem sum_of_squares (n : ℕ) : 6 * ∑ k ∈ Finset.range (n + 1), k ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

theorem double_root (g : ℚ[X]) (a : ℚ) : (derivative ((X - C a) ^ 2 * g)).eval a = 0 := by
  simp [derivative_mul, derivative_pow]

theorem chebyshev_three (t : ℝ) : Real.cos (3 * t) = 4 * Real.cos t ^ 3 - 3 * Real.cos t := Real.cos_three_mul t

theorem chebyshev_recursion (n : ℕ) (t : ℝ) :
    Real.cos ((n + 2) * t) = 2 * Real.cos t * Real.cos ((n + 1) * t) - Real.cos (n * t) := by
  have h1 : (n + 2 : ℝ) * t = (n + 1) * t + t := by ring
  have h2 : (n : ℝ) * t = (n + 1) * t - t := by ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]; ring

theorem growth : 100 ^ 3 = 10 ^ 6 ∧ 10 ^ 30 < 2 ^ 100 ∧ 2 ^ 100 < 10 ^ 31 := by norm_num

end WikiPhysics.PolynomialMain
