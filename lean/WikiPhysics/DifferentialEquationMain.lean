import Mathlib

/-!
# Differential equation — משוואה דיפרנציאלית

* `exponential_unique`: y' = k y on ℝ forces y(t) = y(0) e^{kt}.
* `cooling`, `linear_example`, `logistic`: the closed forms satisfy their equations.
* `characteristic`: x = e^{rt} turns m x'' + c x' + k x into (m r² + c r + k) e^{rt}; `critical_damping`: the car example.
* `lotka_volterra`, `epidemic`: the conserved quantities; `airy_coefficients`, `terminal_speed`; `not_unique`: 0 and t² both solve y' = 2√y at every t ≥ 0; `blow_up`: 1/(1−t) solves y' = y².
* `euler_ten`, `rk4_one`, `rk4_ten`: the numbers of the table; `string_modes`: sin(nπ) = 0.

Pure mathematics, so no experimental axiom. **Not proved here:** the Picard–Lindelöf theorem (it is in Mathlib), convergence orders in general,
the statements on partial differential equations.
-/

namespace WikiPhysics.DifferentialEquationMain

theorem exponential_unique (y : ℝ → ℝ) (k : ℝ) (h : ∀ t, HasDerivAt y (k * y t) t) (t : ℝ) : y t = y 0 * Real.exp (k * t) := by
  have hz : ∀ s, HasDerivAt (fun s => y s * Real.exp (-(k * s))) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => -(k * s)) (-k) s := by simpa using ((hasDerivAt_id' s).const_mul k).neg
    have h2 := (h s).mul h1.exp
    convert h2 using 1
    ring
  have hc : (fun s => y s * Real.exp (-(k * s))) t = (fun s => y s * Real.exp (-(k * s))) 0 :=
    is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0
  have hc' : y t * Real.exp (-(k * t)) = y 0 := by simpa using hc
  rw [← hc', mul_assoc, ← Real.exp_add]; simp

theorem cooling (k A t : ℝ) : HasDerivAt (fun s => 20 + A * Real.exp (-(k * s))) (-k * ((20 + A * Real.exp (-(k * t))) - 20)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(k * s)) (-k) t := by simpa using ((hasDerivAt_id' t).const_mul k).neg
  have h2 := ((h1.exp).const_mul A).const_add 20
  convert h2 using 1
  ring

theorem linear_example (t : ℝ) : HasDerivAt (fun s => s - 1 + Real.exp (-s)) (t - (t - 1 + Real.exp (-t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  have h2 := ((hasDerivAt_id' t).sub_const 1).add h1.exp
  convert h2 using 1
  ring

theorem logistic (A t : ℝ) (h : 1 + A * Real.exp (-t) ≠ 0) :
    HasDerivAt (fun s => (1 + A * Real.exp (-s))⁻¹)
      ((1 + A * Real.exp (-t))⁻¹ * (1 - (1 + A * Real.exp (-t))⁻¹)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  have h2 := (((h1.exp).const_mul A).const_add 1).inv h
  convert h2 using 1
  field_simp
  ring

theorem characteristic (m c k r e' : ℝ) : m * (r ^ 2 * e') + c * (r * e') + k * e' = (m * r ^ 2 + c * r + k) * e' := by ring

theorem critical_damping : (6000 : ℝ) ^ 2 = 4 * 300 * 30000 ∧ (30000 : ℝ) / 300 = 10 ^ 2 := by norm_num

theorem lotka_volterra (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x - x * y) * (1 - 1 / x) + (x * y - y) * (1 - 1 / y) = 0 := by
  have e1 : (x - x * y) * (1 - 1 / x) = (1 - y) * (x - 1) := by field_simp; try ring
  have e2 : (x * y - y) * (1 - 1 / y) = (x - 1) * (y - 1) := by field_simp; try ring
  rw [e1, e2]; ring

/-- the coefficients 1, 1/6, 1/180 satisfy n(n−1)aₙ = aₙ₋₃ -/
theorem airy_coefficients : (3 * 2 : ℚ) * (1 / 6) = 1 ∧ (6 * 5 : ℚ) * (1 / 180) = 1 / 6 ∧ |(1 + 1 / 6 + 1 / 180 : ℝ) - 1.172222| < 0.000001 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem epidemic (S I R0 g : ℝ) (hS : S ≠ 0) (hR : R0 ≠ 0) :
    (R0 * g * S * I - g * I) + (-(R0 * g * S * I)) * (1 - 1 / (R0 * S)) = 0 := by
  field_simp
  ring

theorem terminal_speed : (57 : ℝ) ^ 2 < 80 * 9.81 / 0.24 ∧ 80 * 9.81 / 0.24 < (57.3 : ℝ) ^ 2 := by constructor <;> norm_num

theorem not_unique (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s : ℝ => s ^ 2) (2 * Real.sqrt (t ^ 2)) t ∧
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (2 * Real.sqrt 0) t := by
  constructor
  · rw [Real.sqrt_sq ht]
    simpa using hasDerivAt_pow 2 t
  · simpa using hasDerivAt_const t (0 : ℝ)

theorem blow_up (t : ℝ) (h : 1 - t ≠ 0) : HasDerivAt (fun s => (1 - s)⁻¹) (((1 - t)⁻¹) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id' t).const_sub 1
  have h2 := h1.inv h
  convert h2 using 1
  field_simp

theorem euler_ten : |(1 + 1 / 10 : ℝ) ^ 10 - 2.59374| < 0.00001 := by rw [abs_lt]; constructor <;> norm_num

def rk4 (h : ℚ) : ℚ := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24

/-- one Runge–Kutta step for y' = y, slopes k₁ … k₄ -/
theorem rk4_step (h y : ℚ) :
    let k1 := y
    let k2 := y + h / 2 * k1
    let k3 := y + h / 2 * k2
    let k4 := y + h * k3
    y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4) = rk4 h * y := by
  intro k1 k2 k3 k4
  simp only [k1, k2, k3, k4, rk4]
  ring

theorem rk4_one : rk4 1 = 65 / 24 := by unfold rk4; norm_num

theorem rk4_ten : |((rk4 (1 / 10) : ℚ) : ℝ) ^ 10 - 2.7182797| < 0.0000001 := by
  unfold rk4; push_cast; rw [abs_lt]; constructor <;> norm_num

theorem string_modes (n : ℕ) : Real.sin (n * Real.pi) = 0 := Real.sin_nat_mul_pi n

end WikiPhysics.DifferentialEquationMain
