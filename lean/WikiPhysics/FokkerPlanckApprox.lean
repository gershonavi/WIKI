import Mathlib

/-!
# Fokker–Planck approximation for Coulomb collisions

No experimental axiom. Checked: the impact-parameter integral that produces the
Coulomb logarithm, the zero-flux (Maxwellian) solution of the 1D Fokker–Planck
equation with linear drag, and the Debye length of the worked example.
-/

namespace WikiPhysics.FokkerPlanckApprox

open Real intervalIntegral

/-- `∫_{b_min}^{b_max} db / b = ln(b_max / b_min)`: the origin of ln Λ. -/
theorem coulomb_log_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, x⁻¹ = Real.log (b / a) :=
  integral_inv_of_pos ha hb

/-- Stationary solution of `∂f/∂t = ∂/∂v (γ v f + D ∂f/∂v)`:
`f = exp(-γ v² / (2D))` has zero flux, `D f' = -γ v f`. -/
theorem zero_flux (γ D v : ℝ) (hD : D ≠ 0) :
    HasDerivAt (fun v => Real.exp (-(γ * v ^ 2) / (2 * D)))
      (Real.exp (-(γ * v ^ 2) / (2 * D)) * (-(γ * (2 * v)) / (2 * D))) v ∧
    D * (Real.exp (-(γ * v ^ 2) / (2 * D)) * (-(γ * (2 * v)) / (2 * D)))
      = -(γ * v * Real.exp (-(γ * v ^ 2) / (2 * D))) := by
  constructor
  · have h1 : HasDerivAt (fun v : ℝ => -(γ * v ^ 2) / (2 * D)) (-(γ * (2 * v)) / (2 * D)) v := by
      have := (((hasDerivAt_id v).pow 2).const_mul γ).neg.div_const (2 * D)
      simpa using this
    exact h1.exp
  · first | (field_simp; ring) | field_simp

/-- Debye length² for T = 10 eV, n = 10^19 m⁻³: `ε0 T / (n e) ∈ (5.52, 5.53) × 10⁻¹¹ m²`. -/
theorem debye_sq : (5.52e-11:ℝ) < 8.8541878128e-12 * 10 / (1e19 * 1.602176634e-19) ∧
    8.8541878128e-12 * 10 / (1e19 * 1.602176634e-19) < (5.53e-11:ℝ) := by
  constructor <;> norm_num

/-- Debye length ∈ (7.43, 7.44) μm. -/
theorem debye_len : (7.43e-6:ℝ) < Real.sqrt (8.8541878128e-12 * 10 / (1e19 * 1.602176634e-19)) ∧
    Real.sqrt (8.8541878128e-12 * 10 / (1e19 * 1.602176634e-19)) < 7.44e-6 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Small-angle deflection adds in quadrature: N kicks of size δ give mean square N δ². -/
theorem random_kicks (N δ : ℝ) : N * δ ^ 2 = (Real.sqrt N * δ) ^ 2 ∨ N < 0 := by
  rcases le_or_lt 0 N with h | h
  · left; rw [mul_pow, Real.sq_sqrt h]
  · right; exact h

end WikiPhysics.FokkerPlanckApprox
