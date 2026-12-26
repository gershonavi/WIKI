import Mathlib

/-!
# Static isotropic metric

Checked:
* Schwarzschild in isotropic coordinates: with r = ρ(1 + M/2ρ)²,
  1 - 2M/r = ((1 - M/2ρ)/(1 + M/2ρ))²;
* the worked point ρ = 2M: r = 3.125 M and B = 0.36;
* post-Newtonian coefficients of the exact functions (β = γ = 1) as polynomial identities;
* solar light deflection with γ = 1 is 1.751″.

Experimental axiom: Cassini (Bertotti, Iess, Tortora 2003): γ - 1 = (2.1 ± 2.3) × 10⁻⁵.
Result: general relativity (γ = 1) lies within the bar.
-/

namespace WikiPhysics.StaticIsotropicMetric

noncomputable section

theorem isotropic_schwarzschild (M ρ : ℝ) (hρ : ρ ≠ 0) (h1 : 1 + M / (2 * ρ) ≠ 0) :
    1 - 2 * M / (ρ * (1 + M / (2 * ρ)) ^ 2) = ((1 - M / (2 * ρ)) / (1 + M / (2 * ρ))) ^ 2 := by
  have h2 : 2 * ρ + M ≠ 0 := by
    intro h; apply h1; field_simp; linarith
  first | (field_simp; ring) | field_simp

theorem key_square (x : ℝ) : (1 + x) ^ 2 - 4 * x = (1 - x) ^ 2 := by ring

theorem worked_point : (2 : ℝ) * (1 + 1 / 4) ^ 2 = 3.125 ∧ ((1 - 1 / 4 : ℝ) / (1 + 1 / 4)) ^ 2 = 0.36 ∧
    (1 : ℝ) - 2 / 3.125 = 0.36 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- B = ((1-x)/(1+x))² satisfies B·(1+x)² = (1-x)², and (1-4x+8x²)(1+x)² - (1-x)² = O(x³):
the difference is exactly 12x³ + 8x⁴, so β = 1 -/
theorem B_expansion (x : ℝ) : (1 - 4 * x + 8 * x ^ 2) * (1 + x) ^ 2 - (1 - x) ^ 2 = 12 * x ^ 3 + 8 * x ^ 4 := by
  ring

/-- C = (1+x)⁴ = 1 + 4x + O(x²), so γ = 1 (with 4x = 2M/ρ) -/
theorem C_expansion (x : ℝ) : (1 + x) ^ 4 - (1 + 4 * x) = 6 * x ^ 2 + 4 * x ^ 3 + x ^ 4 := by ring

/-- deflection 4 GM☉/(c² R☉) in arcsec: 5906.5 / 6.957e8 · 206264.806 between 1.750 and 1.752 -/
theorem deflection : (1.750 : ℝ) < 5906.5 / 6.957e8 * 206264.806 ∧ (5906.5 : ℝ) / 6.957e8 * 206264.806 < 1.752 := by
  constructor <;> norm_num

/-- Cassini measurement of γ - 1 -/
axiom gammaMinusOne : ℝ
axiom gammaMinusOne_bar : -0.2e-5 ≤ gammaMinusOne ∧ gammaMinusOne ≤ 4.4e-5

theorem GR_within_error_bar : -0.2e-5 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 4.4e-5 := by
  constructor <;> norm_num

/-- the Newtonian value γ = 0 (γ - 1 = -1) is excluded -/
theorem newtonian_excluded : (-1 : ℝ) < gammaMinusOne := by
  linarith [gammaMinusOne_bar.1]

end

end WikiPhysics.StaticIsotropicMetric
