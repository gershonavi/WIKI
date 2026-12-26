import Mathlib

/-!
# Turbulent kinetic energy

Theory: neutral surface layer, P = u*^3/(κ z) = ε; k-ε closure ν_t = C_μ k²/ε
with ν_t = κ u* z gives k = u*²/√C_μ, so -u'w'/k = √C_μ (= 2 a1, Bradshaw).

Worked example: u* = 0.3 m/s, z = 10 m, κ = 0.4, ν = 1.5e-5 m²/s.

Experimental axiom: Bradshaw's structure parameter a1 = -u'w'/(2k) measured in
boundary layers is about 0.15. The bar [0.14, 0.16] is OUR bar around the
commonly quoted value, not a quoted uncertainty.
Result: the standard C_μ = 0.09 gives a1 = 0.15, inside the bar.
-/

namespace WikiPhysics.TurbulentKineticEnergy

noncomputable section

def production (us κ z : ℝ) : ℝ := us ^ 3 / (κ * z)

theorem production_example : production 0.3 0.4 10 = 0.00675 := by
  unfold production; norm_num

/-- with ν_t = C k²/ε, ε = u*^3/(κ z) and ν_t = κ u* z, one gets k² = u*^4 / C -/
theorem k_squared (us κ z C : ℝ) (hk : κ ≠ 0) (hz : z ≠ 0) (hC : C ≠ 0) :
    κ * us * z * production us κ z / C = us ^ 4 / C := by
  unfold production
  first | (field_simp; ring) | field_simp

/-- k = u*²/√C_μ with C_μ = 0.09: k = 0.3 m²/s² -/
theorem k_example : (0.3 : ℝ) ^ 2 / Real.sqrt 0.09 = 0.3 := by
  rw [show (0.09 : ℝ) = 0.3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem nu_t_example : (0.09 : ℝ) * 0.3 ^ 2 / 0.00675 = 0.4 * 0.3 * 10 := by norm_num

/-- measured Bradshaw structure parameter (our bar) -/
axiom a1 : ℝ
axiom a1_bar : 0.14 ≤ a1 ∧ a1 ≤ 0.16

theorem a1_from_Cmu : Real.sqrt 0.09 / 2 = 0.15 := by
  rw [show (0.09 : ℝ) = 0.3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem a1_within_error_bar : 0.14 ≤ Real.sqrt 0.09 / 2 ∧ Real.sqrt 0.09 / 2 ≤ 0.16 := by
  rw [a1_from_Cmu]; constructor <;> norm_num

/-- Kolmogorov scale: η^4 = ν³/ε ≈ 5.0e-13 m^4, and η between 0.84 mm and 0.845 mm -/
theorem eta4 : (1.5e-5 : ℝ) ^ 3 / 0.00675 = 5e-13 := by norm_num

theorem eta_bounds : (8.4e-4 : ℝ) ^ 4 < 5e-13 ∧ (5e-13 : ℝ) < (8.45e-4) ^ 4 := by
  constructor <;> norm_num

/-- energy-containing scale of the k-ε model: C^{3/4} k^{3/2}/ε = κ z.
Checked through its fourth power: C³ k⁶ / ε⁴ = (κ z)⁴ -/
theorem eddy_scale : (0.09 : ℝ) ^ 3 * 0.3 ^ 6 / 0.00675 ^ 4 = (0.4 * 10) ^ 4 := by norm_num

end

end WikiPhysics.TurbulentKineticEnergy
