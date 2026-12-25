import Mathlib

/-!
# Paschen curve

No experimental axiom: the Townsend coefficients for air (A = 15 cm⁻¹ Torr⁻¹,
B = 365 V cm⁻¹ Torr⁻¹, γ = 0.01, K = ln(1 + 1/γ) ≈ 4.615) are textbook inputs.
The file checks the breakdown condition, the location and value of the minimum
of `V(x) = B x / ln(x / x0)` (x = p d, x0 = K/A), and the worked numbers.
-/

namespace WikiPhysics.PaschenCurve

open Real

/-- Townsend breakdown: if `α d = ln(1 + 1/γ)` then `γ (e^{α d} - 1) = 1`. -/
theorem townsend (γ : ℝ) (hγ : 0 < γ) : γ * (Real.exp (Real.log (1 + 1 / γ)) - 1) = 1 := by
  rw [Real.exp_log (by positivity)]
  first | (field_simp; ring) | field_simp

/-- Paschen voltage as a function of `x = p d`. -/
noncomputable def V (B x0 x : ℝ) : ℝ := B * x / Real.log (x / x0)

/-- At `x = e · x0` the voltage is `e · B · x0`. -/
theorem V_at_min (B x0 : ℝ) (hx0 : 0 < x0) : V B x0 (Real.exp 1 * x0) = Real.exp 1 * B * x0 := by
  have hx0' : x0 ≠ 0 := hx0.ne'
  unfold V
  rw [show Real.exp 1 * x0 / x0 = Real.exp 1 by field_simp, Real.log_exp]
  ring

/-- It is the minimum on the physical branch `x > x0`: `V(x) ≥ e B x0`. -/
theorem V_ge_min (B x0 x : ℝ) (hB : 0 < B) (hx0 : 0 < x0) (hx : x0 < x) :
    Real.exp 1 * B * x0 ≤ V B x0 x := by
  unfold V
  have hu : 1 < x / x0 := by rw [lt_div_iff₀ hx0]; linarith
  have hlog : 0 < Real.log (x / x0) := Real.log_pos hu
  rw [le_div_iff₀ hlog]
  -- need: e · log u ≤ u with u = x/x0, from log(u/e) ≤ u/e - 1
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.log (x / x0 / Real.exp 1) ≤ x / x0 / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) he.ne', Real.log_exp] at h1
  have h2 : Real.exp 1 * Real.log (x / x0) ≤ x / x0 := by
    have h3 : Real.log (x / x0) ≤ x / x0 / Real.exp 1 := by linarith
    calc Real.exp 1 * Real.log (x / x0) ≤ Real.exp 1 * (x / x0 / Real.exp 1) :=
          mul_le_mul_of_nonneg_left h3 he.le
      _ = x / x0 := by field_simp
  have hx0' : x0 ≠ 0 := hx0.ne'
  calc Real.exp 1 * B * x0 * Real.log (x / x0)
      = B * x0 * (Real.exp 1 * Real.log (x / x0)) := by ring
    _ ≤ B * x0 * (x / x0) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = B * x := by field_simp

/-- Air: `V_min = e · B · K / A = e · 365 · 4.615 / 15 ∈ (305, 306)` V. -/
theorem air_vmin : (305:ℝ) < Real.exp 1 * 365 * (4.615 / 15) ∧
    Real.exp 1 * 365 * (4.615 / 15) < 306 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> nlinarith

/-- `(p d)_min = e K / A ∈ (0.836, 0.837)` Torr·cm. -/
theorem air_pdmin : (0.836:ℝ) < Real.exp 1 * (4.615 / 15) ∧ Real.exp 1 * (4.615 / 15) < 0.837 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> nlinarith

end WikiPhysics.PaschenCurve
