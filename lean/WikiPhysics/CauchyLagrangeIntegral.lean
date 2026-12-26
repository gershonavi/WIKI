import Mathlib

/-!
# Cauchy–Lagrange integral `∂φ/∂t + v²/2 + p/ρ + gz = F(t)`

No experimental axiom. Checked: the U-tube oscillation derived from the integral
(`L ḧ = -2 g h`), its frequency and period for L = 1 m, the Rayleigh bubble equation
obtained from the integral at the bubble wall, and the collapse-time example.
-/

namespace WikiPhysics.CauchyLagrangeIntegral

open Real

/-- U-tube: `h = A cos(ω t)` satisfies `L ḧ + 2 g h = 0` when `L ω² = 2 g`. -/
theorem utube (A ω L g t : ℝ) (hω : L * ω ^ 2 = 2 * g) :
    HasDerivAt (fun t => -(A * ω * Real.sin (ω * t))) (-(A * ω ^ 2 * Real.cos (ω * t))) t ∧
    L * (-(A * ω ^ 2 * Real.cos (ω * t))) + 2 * g * (A * Real.cos (ω * t)) = 0 := by
  constructor
  · have h1 : HasDerivAt (fun t => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have := ((h1.sin).const_mul (A * ω)).neg
    convert this using 1
    ring
  · have : L * (-(A * ω ^ 2 * Real.cos (ω * t))) = -(A * Real.cos (ω * t)) * (L * ω ^ 2) := by ring
    rw [this, hω]; ring

/-- `ω = √(2g/L)` for L = 1 m, g = 9.81: ω ∈ (4.42, 4.43) s⁻¹. -/
theorem utube_omega : (4.42:ℝ) < Real.sqrt (2 * 9.81 / 1) ∧ Real.sqrt (2 * 9.81 / 1) < 4.43 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Period `2π/ω` ∈ (1.41, 1.43) s. -/
theorem utube_period (ω : ℝ) (h1 : 4.42 < ω) (h2 : ω < 4.43) : 1.41 < 2 * π / ω ∧ 2 * π / ω < 1.43 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hω : 0 < ω := by linarith
  constructor
  · rw [lt_div_iff₀ hω]; nlinarith
  · rw [div_lt_iff₀ hω]; nlinarith

/-- Rayleigh equation from the integral at r = R with `φ = -R² Ṙ / r`:
`∂φ/∂t + v²/2 = -(2Ṙ² + R R̈) + Ṙ²/2 = -(R R̈ + (3/2) Ṙ²)`. -/
theorem rayleigh_from_integral (R Rd Rdd : ℝ) :
    -(2 * Rd ^ 2 + R * Rdd) + Rd ^ 2 / 2 = -(R * Rdd + 3 / 2 * Rd ^ 2) := by ring

/-- Rayleigh collapse time `0.915 R0 √(ρ/Δp)` for R0 = 1 mm, ρ = 1000, Δp = 10⁵ Pa: 91.5 μs. -/
theorem collapse_time : (915 / 1000 : ℝ) * (1 / 1000) * Real.sqrt (1000 / 100000) = 915 / 10000000 := by
  rw [show (1000:ℝ) / 100000 = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end WikiPhysics.CauchyLagrangeIntegral
