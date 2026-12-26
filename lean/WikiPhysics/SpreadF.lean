import Mathlib

/-!
# Spread F — ionosonde echoes and Rayleigh–Taylor growth

No experimental axiom: illustrative F-region parameters (g = 9.5 m/s²,
ν_in = 0.2 s⁻¹, L = 10 km, upward drift 30 m/s).
-/

namespace WikiPhysics.SpreadF

open Real

/-- Virtual height `h' = c t / 2`: a 2 ms echo delay corresponds to ≈ 300 km. -/
theorem virtual_height : (299.7e3:ℝ) < 299792458 * 2e-3 / 2 ∧ (299792458:ℝ) * 2e-3 / 2 < 299.8e3 := by
  constructor <;> norm_num

/-- Collisional Rayleigh–Taylor growth `γ = g / (ν_in L)` = 9.5/(0.2·10^4) = 4.75e-3 s⁻¹. -/
theorem rt_rate : (9.5:ℝ) / (0.2 * 1e4) = 4.75e-3 := by norm_num

/-- e-folding time `1/γ` ∈ (210, 211) s. -/
theorem efold : (210:ℝ) < 1 / 4.75e-3 ∧ (1:ℝ) / 4.75e-3 < 211 := by
  constructor <;> norm_num

/-- With an upward E×B drift V the rate becomes `(g/ν + V)/L`; V = 30 m/s raises it to 7.75e-3 s⁻¹. -/
theorem rt_with_drift : ((9.5:ℝ) / 0.2 + 30) / 1e4 = 7.75e-3 := by norm_num

/-- Growth is faster for a steeper bottomside gradient (smaller L). -/
theorem steeper_faster (g ν L₁ L₂ : ℝ) (hg : 0 < g) (hν : 0 < ν) (h1 : 0 < L₁) (h12 : L₁ < L₂) :
    g / (ν * L₂) < g / (ν * L₁) := by
  apply div_lt_div_of_pos_left hg (by positivity)
  nlinarith

/-- Exponential growth: after time t the perturbation is `δ0 e^{γ t}`; reaching a factor F
takes `t = ln F / γ` (exact). -/
theorem growth_time (γ F : ℝ) (hγ : γ ≠ 0) (hF : 0 < F) : Real.exp (γ * (Real.log F / γ)) = F := by
  rw [show γ * (Real.log F / γ) = Real.log F by field_simp, Real.exp_log hF]

end WikiPhysics.SpreadF
