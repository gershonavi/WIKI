import WikiPhysics.Basic

/-!
# Anti-de Sitter space — embedding identities, curvature constants, and why our universe is not AdS

* Experimental axiom: dark-energy density parameter, Planck 2018 (TT,TE,EE+lowE+lensing),
  Ω_Λ = 0.6847 ± 0.0073.
* Exclusion: AdS requires Λ < 0, i.e. Ω_Λ < 0; every value in the bar is positive, so a vacuum
  AdS universe (and any Λ ≤ 0) is excluded; the sign agrees with de Sitter. This is a statement
  about the sign of Λ only; AdS remains a mathematical and theoretical tool (AdS/CFT).
* Propagated: Λ = 3 Ω_Λ H₀²/c² with H₀ = 67.4 km/s/Mpc gives Λ ≈ 1.09 × 10⁻⁵² m⁻².
* Theory (algebra): the global and CTC parametrisations satisfy the quasi-sphere equation;
  Λ = −(n−1)(n−2)/(2α²) and R = −n(n−1)/α² for n = 4, 5; f(r) = 1 + r²/α² at r = α.
-/

namespace WikiPhysics.AntiDeSitterSpace

def planckOmegaL : Bar := ⟨0.6847 - 0.0073, 0.6847 + 0.0073⟩

axiom omegaL : ℝ
axiom omegaL_measured : planckOmegaL.mem omegaL

theorem positive_lambda (x : ℝ) (hx : planckOmegaL.mem x) : 0 < x := by
  obtain ⟨h1, _⟩ := hx
  have h1' : (0.6847 - 0.0073 : ℝ) ≤ x := h1
  linarith

theorem ads_excluded (x : ℝ) (hx : planckOmegaL.mem x) : ¬ x ≤ 0 := by
  have := positive_lambda x hx; linarith

/-- Λ = 3 Ω_Λ H₀²/c², with H₀ = 67.4 km/s/Mpc = 67.4e3/3.0857e22 s⁻¹, lies in
[1.07, 1.11] × 10⁻⁵² m⁻² for Ω_Λ in the bar. -/
theorem lambda_value (x : ℝ) (hx : planckOmegaL.mem x) :
    (1.07e-52 : ℝ) ≤ 3 * x * (67.4e3 / 3.0857e22)^2 / 299792458^2 ∧
    3 * x * (67.4e3 / 3.0857e22)^2 / 299792458^2 ≤ (1.11e-52 : ℝ) := by
  obtain ⟨h1, h2⟩ := hx
  have h1' : (0.6847 - 0.0073 : ℝ) ≤ x := h1
  have h2' : x ≤ (0.6847 + 0.0073 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

/-- Global coordinates: X₁ = α cosh ρ cos τ, X₂ = α cosh ρ sin τ, |X⃗| = α sinh ρ satisfy
−X₁² − X₂² + |X⃗|² = −α². -/
theorem global_on_quasisphere (α ρ τ : ℝ) :
    -(α * Real.cosh ρ * Real.cos τ)^2 - (α * Real.cosh ρ * Real.sin τ)^2 + (α * Real.sinh ρ)^2
      = -α^2 := by
  have h1 := Real.cosh_sq_sub_sinh_sq ρ
  have h2 := Real.sin_sq_add_cos_sq τ
  linear_combination (-(α^2) * Real.cosh ρ ^ 2) * h2 - α^2 * h1

/-- The closed timelike curve t₁ = α sin τ, t₂ = α cos τ, x = 0 lies on the quasi-sphere. -/
theorem ctc_on_quasisphere (α τ : ℝ) :
    -(α * Real.sin τ)^2 - (α * Real.cos τ)^2 = -α^2 := by
  have h := Real.sin_sq_add_cos_sq τ
  linear_combination (-(α^2)) * h

/-- Λ = −(n−1)(n−2)/(2α²): −3/α² in 4 dimensions, −6/α² in 5. -/
theorem lambda_dims (α : ℝ) : -((4 - 1) * (4 - 2) : ℝ) / 2 / α^2 = -3 / α^2 ∧
    -((5 - 1) * (5 - 2) : ℝ) / 2 / α^2 = -6 / α^2 := by
  constructor <;> ring

/-- Scalar curvature R = −n(n−1)/α²: −12/α² in 4 dimensions; and R = 4Λ in 4D. -/
theorem scalar_curvature_4d (α : ℝ) : -(4 * (4 - 1) : ℝ) / α^2 = 4 * (-3 / α^2) := by ring

/-- f(r) = 1 + r²/α² equals 2 at r = α. -/
theorem f_at_alpha (α : ℝ) (h : α ≠ 0) : 1 + α^2 / α^2 = 2 := by
  rw [div_self (pow_ne_zero 2 h)]; norm_num

end WikiPhysics.AntiDeSitterSpace
