import WikiPhysics.Basic

/-!
# Finite element method (שיטת האלמנטים הסופיים)

* **No experimental axiom.** The article is about a numerical method; every number in it is
  an exact computation, checked here.
* **The 1-D model problem** `−u'' = 1` on `[0, 1]`, `u(0) = u(1) = 0`, four linear elements
  (`h = 1/4`):
  - `fem_system_solution`: `U = (3/32, 1/8, 3/32)` solves `(1/h) tridiag(−1, 2, −1) U = h (1, 1, 1)`;
  - `nodal_exactness`: these are exactly the values of `u(x) = x(1 − x)/2` at the nodes;
  - `midpoint_interpolation_error`: for this `u`, the gap between `u` and its chord on any
    interval `[a, b]` at the midpoint is `(b − a)²/8` (for `h = 1/4`: `1/128`);
  - `energy_quadratic_form`: `wᵀ tridiag(−1, 2, −1) w = w₁² + (w₁ − w₂)² + (w₂ − w₃)² + w₃²`,
    so the stiffness matrix is positive definite and the FE solution is the unique minimizer
    of the discrete energy;
  - `energy_minimum`: `J(U + w) − J(U) = ½ wᵀ K w` for `J(V) = ½ VᵀKV − FᵀV` when `KU = F`.
* **Elements.** `bar_element`: two springs `k₁ = 2 × 10⁷`, `k₂ = 10⁷` N/m in series with
  10 kN at the end give `u = (5 × 10⁻⁴, 1.5 × 10⁻³)` m; `triangle_rows_sum_zero`: the P1 stiffness
  matrix of the right isosceles triangle, `½ [[2, −1, −1], [−1, 1, 0], [−1, 0, 1]]`, has zero
  row sums (constants have no energy).
* **Not checked.** The convergence plot (computed numerically in the figure), Céa's lemma in
  general, and the history.
-/

namespace WikiPhysics.FiniteElementMethod

noncomputable section

/-! ## The 1-D model problem -/

theorem fem_system_solution :
    4 * (2 * (3/32 : ℝ) - 1/8) = 1/4 ∧
    4 * (-(3/32 : ℝ) + 2 * (1/8) - 3/32) = 1/4 ∧
    4 * (-(1/8 : ℝ) + 2 * (3/32)) = 1/4 := by
  norm_num

def u (x : ℝ) : ℝ := x * (1 - x) / 2

theorem nodal_exactness : u (1/4) = 3/32 ∧ u (1/2) = 1/8 ∧ u (3/4) = 3/32 := by
  unfold u; norm_num

theorem midpoint_interpolation_error (a b : ℝ) :
    u ((a + b) / 2) - (u a + u b) / 2 = (b - a) ^ 2 / 8 := by
  unfold u; ring

theorem midpoint_error_quarter : ((1/4 : ℝ)) ^ 2 / 8 = 1/128 := by norm_num

theorem energy_quadratic_form (w1 w2 w3 : ℝ) :
    w1 * (2 * w1 - w2) + w2 * (-w1 + 2 * w2 - w3) + w3 * (-w2 + 2 * w3)
      = w1 ^ 2 + (w1 - w2) ^ 2 + (w2 - w3) ^ 2 + w3 ^ 2 := by ring

theorem energy_positive (w1 w2 w3 : ℝ) (h : w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) :
    0 < w1 * (2 * w1 - w2) + w2 * (-w1 + 2 * w2 - w3) + w3 * (-w2 + 2 * w3) := by
  rw [energy_quadratic_form]
  have s1 := sq_nonneg w1; have s2 := sq_nonneg (w1 - w2)
  have s3 := sq_nonneg (w2 - w3); have s4 := sq_nonneg w3
  rcases h with h | h | h
  · have hp := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at hp; linarith
  · have hp := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at hp
    nlinarith [sq_nonneg (2 * w1 - w2), sq_nonneg (2 * w3 - w2)]
  · have hp := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at hp; linarith

/-- For a symmetric bilinear form on scalars `k`, with `k U = F`:
`J(U + w) − J(U) = ½ k w²` where `J(V) = ½ k V² − F V`. (The scalar case of the matrix identity.) -/
theorem energy_minimum (k U F w : ℝ) (hKU : k * U = F) :
    (1/2 * k * (U + w) ^ 2 - F * (U + w)) - (1/2 * k * U ^ 2 - F * U) = 1/2 * k * w ^ 2 := by
  rw [← hKU]; ring

/-! ## Elements -/

theorem bar_element :
    (2e7 + 1e7 : ℝ) * 5e-4 - 1e7 * 1.5e-3 = 0 ∧ -(1e7 : ℝ) * 5e-4 + 1e7 * 1.5e-3 = 1e4 := by
  norm_num

theorem triangle_rows_sum_zero :
    (2 : ℝ) + (-1) + (-1) = 0 ∧ (-1 : ℝ) + 1 + 0 = 0 ∧ (-1 : ℝ) + 0 + 1 = 0 := by norm_num

end

end WikiPhysics.FiniteElementMethod
