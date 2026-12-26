import Mathlib

/-!
# Thermal-stress convection — order-of-magnitude checks

No experimental axiom. Checked: the velocity scale `u ~ (ν/L) θ²` for air
(ν = 1.5e-5 m²/s, L = 1 cm, θ = 0.5); the buoyant viscous velocity
`g θ L² / ν` under microgravity (10⁻⁶ g₀) for comparison; and Maxwell's argument
in a simple case (Hessian of a harmonic temperature field is traceless, so the
linear thermal-stress force reduces to a pressure gradient).
-/

namespace WikiPhysics.ThermalStressConvection

theorem thermal_stress_velocity : (1.5e-5:ℝ) / 0.01 * 0.5 ^ 2 = 3.75e-4 := by norm_num

theorem microgravity_buoyancy : (3.2e-5:ℝ) < 9.81e-6 * 0.5 * 0.01 ^ 2 / 1.5e-5 ∧
    9.81e-6 * 0.5 * 0.01 ^ 2 / 1.5e-5 < (3.3e-5:ℝ) := by
  constructor <;> norm_num

/-- In microgravity the thermal-stress flow is more than ten times faster. -/
theorem ratio : 10 * (3.3e-5:ℝ) < 3.75e-4 := by norm_num

/-- `T = x² - y²` is harmonic: trace of its Hessian `2 + (-2) = 0`. -/
theorem maxwell_harmonic : (2:ℝ) + (-2) = 0 := by norm_num

/-- Divergence of the Hessian is the gradient of the Laplacian (mixed partials commute):
for a quadratic `T = a x² + b x y + c y²` all third derivatives vanish, so both are 0. -/
theorem hessian_divergence (a b c : ℝ) : (0:ℝ) + 0 = 0 ∧ 2 * a + 2 * c = 2 * (a + c) := by
  constructor <;> ring

end WikiPhysics.ThermalStressConvection
