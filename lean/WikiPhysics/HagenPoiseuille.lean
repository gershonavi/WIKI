import Mathlib

/-!
# Hagen–Poiseuille law

Theory: u(r) = G/(4μ) (R² - r²) solves (1/r) d/dr (r du/dr) = -G/μ with u(R) = 0;
Q = ∫₀ᴿ 2π r u dr = π G R⁴/(8μ); Darcy f = 64/Re.

Worked example: needle L = 25 mm, R = 0.25 mm, water μ = 1.0016e-3 Pa·s, Q = 1e-7 m³/s.

No experimental axiom: the viscosity is a standard reference input, and the checks
are consequences of the formulas.
-/

namespace WikiPhysics.HagenPoiseuille

open intervalIntegral

noncomputable section

def u (G μ R r : ℝ) : ℝ := G / (4 * μ) * (R ^ 2 - r ^ 2)

theorem no_slip (G μ R : ℝ) : u G μ R R = 0 := by unfold u; ring

/-- du/dr = -G r/(2μ) -/
theorem du (G μ R r : ℝ) (hμ : μ ≠ 0) :
    HasDerivAt (fun r => u G μ R r) (-(G * r / (2 * μ))) r := by
  unfold u
  have h : HasDerivAt (fun r : ℝ => R ^ 2 - r ^ 2) (0 - 2 * r ^ 1 * 1) r := by
    exact (hasDerivAt_const r (R ^ 2)).sub ((hasDerivAt_id r).pow 2)
  convert h.const_mul (G / (4 * μ)) using 1
  first | (field_simp; ring) | ring | field_simp

/-- r du/dr = -G r²/(2μ) has derivative -G r/μ, i.e. (1/r)(r u')' = -G/μ -/
theorem flux_derivative (G μ r : ℝ) (hμ : μ ≠ 0) :
    HasDerivAt (fun r : ℝ => -(G * r ^ 2 / (2 * μ))) (-(G * r / μ)) r := by
  have h := (hasDerivAt_pow 2 r).const_mul (G / (2 * μ))
  convert h.neg using 1
  · funext x; ring
  · first | (simp; field_simp; ring) | (field_simp; ring) | (simp; field_simp) | (norm_num; field_simp; ring)

/-- the flow-rate integral: ∫₀ᴿ (R² r - r³) dr = R⁴/4 -/
theorem integral_profile (R : ℝ) : ∫ r in (0 : ℝ)..R, (R ^ 2 * r - r ^ 3) = R ^ 4 / 4 := by
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · simp [integral_pow]; ring
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact (continuous_pow 3).intervalIntegrable _ _

/-- hence Q = (π G/(2μ)) · R⁴/4 = π G R⁴/(8μ) -/
theorem flow_rate (G μ R : ℝ) (hμ : μ ≠ 0) : Real.pi * G / (2 * μ) * (R ^ 4 / 4) = Real.pi * G * R ^ 4 / (8 * μ) := by
  first | (field_simp; ring) | field_simp

/-- mean velocity is half the maximum: (π G R⁴/8μ)/(π R²) = (G R²/4μ)/2 -/
theorem mean_half (G μ R : ℝ) (hμ : μ ≠ 0) (hR : R ≠ 0) :
    (Real.pi * G * R ^ 4 / (8 * μ)) / (Real.pi * R ^ 2) = (G * R ^ 2 / (4 * μ)) / 2 := by
  have hp := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

/-- f = 64/Re from Δp = 32 μ L ū/D² -/
theorem darcy (μ L ub D ρ : ℝ) (hμ : μ ≠ 0) (hL : L ≠ 0) (hu : ub ≠ 0) (hD : D ≠ 0) (hρ : ρ ≠ 0) :
    (32 * μ * L * ub / D ^ 2) / (L / D * (ρ * ub ^ 2 / 2)) = 64 / (ρ * ub * D / μ) := by
  first | (field_simp; ring) | field_simp

/-- needle example: Δp between 1630 and 1635 Pa -/
theorem needle_dp :
    1630 < 8 * 1.0016e-3 * 0.025 * 1e-7 / (Real.pi * (2.5e-4) ^ 4) ∧
    8 * 1.0016e-3 * 0.025 * 1e-7 / (Real.pi * (2.5e-4) ^ 4) < 1635 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- a 10 % narrower needle needs 1/0.9⁴ ≈ 1.524 times the pressure -/
theorem narrower : 1.52 < 1 / (0.9 : ℝ) ^ 4 ∧ 1 / (0.9 : ℝ) ^ 4 < 1.53 := by
  constructor <;> norm_num

end

end WikiPhysics.HagenPoiseuille
