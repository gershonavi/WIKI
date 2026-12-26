import Mathlib

/-!
# Wakes

No experimental axiom. Checked: the momentum deficit of the laminar far-wake
similarity profile `u_d = (A/√x) exp(-U y²/(4 ν x))` is independent of x
(Gaussian integral), the Strouhal-frequency example, and the Kelvin ship-wake
half-angle relation `sin θ = 1/3 ⇒ cos θ = 2√2/3`.
-/

namespace WikiPhysics.WakeFlow

open Real MeasureTheory

/-- `∫ (A/√x) e^{-U y²/(4νx)} dy = A √(4πν/U)` for every x > 0. -/
theorem momentum_deficit (A U ν x : ℝ) (hU : 0 < U) (hν : 0 < ν) (hx : 0 < x) :
    ∫ y : ℝ, A / Real.sqrt x * Real.exp (-(U / (4 * ν * x)) * y ^ 2)
      = A / Real.sqrt x * Real.sqrt (π / (U / (4 * ν * x))) := by
  rw [integral_const_mul, integral_gaussian]

theorem deficit_const (A U ν x : ℝ) (hU : 0 < U) (hν : 0 < ν) (hx : 0 < x) :
    A / Real.sqrt x * Real.sqrt (π / (U / (4 * ν * x))) = A * Real.sqrt (4 * π * ν / U) := by
  have h1 : π / (U / (4 * ν * x)) = (4 * π * ν / U) * x := by
    field_simp
  rw [h1, Real.sqrt_mul (by positivity)]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  field_simp

/-- Aeolian tone: St = 0.2, U = 5 m/s, d = 1 cm ⇒ f = 100 Hz. -/
theorem aeolian : (2 / 10 : ℝ) * 5 / (1 / 100) = 100 := by norm_num

/-- Kelvin wake: `sin θ = 1/3` ⇒ `cos θ = √8/3` (θ ≈ 19.47°). -/
theorem kelvin (θ : ℝ) (hs : Real.sin θ = 1 / 3) (hc : 0 ≤ Real.cos θ) :
    Real.cos θ = Real.sqrt 8 / 3 := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [hs] at h
  have hc2 : Real.cos θ ^ 2 = 8 / 9 := by linarith
  have : Real.cos θ = Real.sqrt (8 / 9) := by
    rw [← hc2, Real.sqrt_sq hc]
  rw [this, Real.sqrt_div (by norm_num), show Real.sqrt 9 = 3 by
    rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

end WikiPhysics.WakeFlow
