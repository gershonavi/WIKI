import Mathlib

/-!
# Dynamical system — מערכת דינמית

* `flow_exp`: Φᵗ(x) = x e^{kt} satisfies Φ^{t+s} = Φᵗ ∘ Φˢ.
* `savings_*`: the map 1.05x − 10 fixes 200, and multiplies the distance from 200 by 1.05.
* `logistic_fixed`, `logistic_multiplier`: 1 − 1/r is a fixed point with derivative 2 − r.
* `two_cycle`: every root of r²x² − r(r+1)x + (r+1) = 0 satisfies f(f(x)) = x;
  `two_cycle_numbers`: for r = 3.2 the roots are near 0.7995 and 0.5130; `two_cycle_stability`.
* `logistic_four`: 4 sin²θ (1 − sin²θ) = sin²(2θ).
* `horizon`: 2³³ < 10¹⁰ < 2³⁴.
* `pendulum_energy`, `lotka_volterra`: the two conserved quantities (algebraic form of dE/dt = 0).
* `cat_*`: determinant 1, |det(Mⁿ − I)| = 1, 5, 16, 45, M¹⁰ = 1 mod 5 and M²⁵ = 1 mod 101.

No experimental axiom: the statements are mathematical. Hartman–Grobman, Poincaré–Bendixson, KAM and Birkhoff's
theorem are quoted in the article, not proved here.
-/

namespace WikiPhysics.DynamicalSystemExamples

noncomputable section

theorem flow_exp (k x s t : ℝ) :
    x * Real.exp (k * (t + s)) = (x * Real.exp (k * s)) * Real.exp (k * t) := by
  rw [mul_add, Real.exp_add]; ring

theorem savings_fixed : (1.05 : ℝ) * 200 - 10 = 200 := by norm_num
theorem savings_error (x : ℝ) : (1.05 * x - 10) - 200 = 1.05 * (x - 200) := by ring

/-- logistic map -/
def f (r x : ℝ) : ℝ := r * x * (1 - x)

theorem logistic_fixed (r : ℝ) (hr : r ≠ 0) : f r (1 - 1 / r) = 1 - 1 / r := by
  have h : r * (1 / r) = 1 := mul_one_div_cancel hr
  unfold f
  calc r * (1 - 1 / r) * (1 - (1 - 1 / r)) = (r * (1 / r)) * (1 - 1 / r) := by ring
    _ = 1 - 1 / r := by rw [h, one_mul]

theorem logistic_multiplier (r : ℝ) (hr : r ≠ 0) : r * (1 - 2 * (1 - 1 / r)) = 2 - r := by
  have h : r * (1 / r) = 1 := mul_one_div_cancel hr
  calc r * (1 - 2 * (1 - 1 / r)) = 2 * (r * (1 / r)) - r := by ring
    _ = 2 - r := by rw [h]; ring

theorem two_cycle (r x : ℝ) (h : r ^ 2 * x ^ 2 - r * (r + 1) * x + (r + 1) = 0) : f r (f r x) = x := by
  unfold f
  have key : r * (r * x * (1 - x)) * (1 - r * x * (1 - x)) - x
      = -x * (r * x - r + 1) * (r ^ 2 * x ^ 2 - r * (r + 1) * x + (r + 1)) := by ring
  have : r * (r * x * (1 - x)) * (1 - r * x * (1 - x)) - x = 0 := by rw [key, h, mul_zero]
  linarith

theorem two_cycle_numbers :
    (0.7994 : ℝ) < (4.2 + Real.sqrt 0.84) / 6.4 ∧ (4.2 + Real.sqrt 0.84) / 6.4 < 0.7995 ∧
      (0.5130 : ℝ) < (4.2 - Real.sqrt 0.84) / 6.4 ∧ (4.2 - Real.sqrt 0.84) / 6.4 < 0.5131 := by
  have s1 : (0.9165 : ℝ) < Real.sqrt 0.84 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 0.84 < 0.9166 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- product of the derivatives on the 2-cycle, from the sum and the product of the two roots -/
theorem two_cycle_stability (r a b : ℝ) (hr : r ≠ 0) (hs : r * (a + b) = r + 1) (hp : r ^ 2 * (a * b) = r + 1) :
    (r * (1 - 2 * a)) * (r * (1 - 2 * b)) = 4 + 2 * r - r ^ 2 := by
  have : (r * (1 - 2 * a)) * (r * (1 - 2 * b)) = r ^ 2 - 2 * r * (r * (a + b)) + 4 * (r ^ 2 * (a * b)) := by ring
  rw [this, hs, hp]; ring

theorem logistic_four (θ : ℝ) : f 4 (Real.sin θ ^ 2) = Real.sin (2 * θ) ^ 2 := by
  unfold f
  have h : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    linarith
  rw [h, Real.sin_two_mul]; ring

theorem horizon : (2 : ℕ) ^ 33 < 10 ^ 10 ∧ (10 : ℕ) ^ 10 < 2 ^ 34 := by norm_num

theorem pendulum_energy (ω s : ℝ) : ω * (-s) + s * ω = 0 := by ring

theorem lotka_volterra (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (1 - 1 / x) * (x * (1 - y)) + (1 - 1 / y) * (y * (x - 1)) = 0 := by
  have h1 : 1 / x * x = 1 := one_div_mul_cancel hx
  have h2 : 1 / y * y = 1 := one_div_mul_cancel hy
  calc (1 - 1 / x) * (x * (1 - y)) + (1 - 1 / y) * (y * (x - 1))
      = (x - 1 / x * x) * (1 - y) + (y - 1 / y * y) * (x - 1) := by ring
    _ = 0 := by rw [h1, h2]; ring

end

/-- Fibonacci-type recursion for the entries of Mⁿ, M = !![2,1;1,1]: Mⁿ = !![a, b; b, a − b] -/
def catPow : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => let p := catPow n; (2 * p.1 + p.2, p.1 + p.2)

theorem cat_powers :
    catPow 1 = (2, 1) ∧ catPow 2 = (5, 3) ∧ catPow 3 = (13, 8) ∧ catPow 4 = (34, 21) := by decide

theorem cat_det : (2 : ℤ) * 1 - 1 * 1 = 1 := by norm_num

/-- |det(Mⁿ − I)| for n = 1, 2, 3, 4 -/
theorem cat_periodic_points :
    ((2 - 1) * (1 - 1) - 1 * 1 : ℤ) = -1 ∧ ((5 - 1) * (2 - 1) - 3 * 3 : ℤ) = -5 ∧
      ((13 - 1) * (5 - 1) - 8 * 8 : ℤ) = -16 ∧ ((34 - 1) * (13 - 1) - 21 * 21 : ℤ) = -45 := by norm_num

/-- the entries of Mⁿ are Fibonacci numbers -/
theorem cat_fib (n : ℕ) : catPow n = (Nat.fib (2 * n + 1), Nat.fib (2 * n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : Nat.fib (2 * (n + 1)) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := Nat.fib_add_two
    have h2 : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
    have h3 : Nat.fib (2 * n + 2) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := Nat.fib_add_two
    have e : catPow (n + 1) = (2 * (catPow n).1 + (catPow n).2, (catPow n).1 + (catPow n).2) := rfl
    rw [e, ih, h2, h3, h1]
    refine Prod.ext ?_ ?_
    · show 2 * Nat.fib (2 * n + 1) + Nat.fib (2 * n) = Nat.fib (2 * n + 1) + (Nat.fib (2 * n) + Nat.fib (2 * n + 1))
      omega
    · show Nat.fib (2 * n + 1) + Nat.fib (2 * n) = Nat.fib (2 * n) + Nat.fib (2 * n + 1)
      omega

theorem cat_period_5 : Nat.fib 21 % 5 = 1 ∧ Nat.fib 20 % 5 = 0 := by
  first | decide | norm_num

theorem cat_period_101 : Nat.fib 51 % 101 = 1 ∧ Nat.fib 50 % 101 = 0 := by
  first | norm_num | decide

end WikiPhysics.DynamicalSystemExamples
