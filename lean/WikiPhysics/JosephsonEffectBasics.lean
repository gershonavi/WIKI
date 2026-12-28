import Mathlib

/-!
# Josephson effect — אפקט ג'וזפסון

e and h are exact SI constants.

* `real_and_imaginary`: the coupled-wave equation in polar form splits into the current and the phase equation (algebra of the real and imaginary parts).
* `phase_rate`: subtracting the two phase equations for equal densities leaves ħ·φ' = E₁ − E₂ = 2eV.
* `product_of_waves`: sin(ωt)·cos(φ₀ + ω₀t) splits into sum and difference frequencies; `locked`: for ω₀ = ω one term is constant.
* `two_junctions`: sin(φ + δ) + sin(φ − δ) = 2 cos δ sin φ, the SQUID interference; `half_current`: sin(π/6) = 1/2.
* `one_microvolt`, `step_ten_gigahertz`, `ten_volts`, `junction_field`, `squid_period`: worked numbers.
* `conventional_value_within_error_bar`: the exact 2e/h lies inside the conventional value of 1990, 483597.9 GHz/V, with the PUBLISHED relative
  uncertainty 0.4·10⁻⁶ (axiom, CIPM recommendation of 1988 as quoted by NIST).
-/

namespace WikiPhysics.JosephsonEffectBasics

noncomputable section

def h : ℝ := 6.62607015e-34
def e : ℝ := 1.602176634e-19

/-- (i·p − q) = E·r + K·s·(c + i·σ) with c = cos φ, σ = sin φ -/
theorem real_and_imaginary (p q E r K s c σ : ℝ) (H : Complex.I * p - q = E * r + K * s * (c + Complex.I * σ)) :
    p = K * s * σ ∧ -q = E * r + K * s * c := by
  have hre := congrArg Complex.re H
  have him := congrArg Complex.im H
  simp at hre him
  constructor
  · linarith
  · linarith

theorem phase_rate (hb d1 d2 E1 E2 K c V q : ℝ) (h1 : hb * d1 = -E1 - K * c) (h2 : hb * d2 = -E2 - K * c) (hV : E1 - E2 = 2 * q * V) :
    hb * (d2 - d1) = 2 * q * V := by linarith

theorem product_of_waves (a b : ℝ) : Real.sin a * Real.cos b = (Real.sin (b + a) - Real.sin (b - a)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]; ring

theorem locked (f w t : ℝ) : (f + w * t) - w * t = f := by ring

theorem two_junctions (φ δ : ℝ) : Real.sin (φ + δ) + Real.sin (φ - δ) = 2 * Real.cos δ * Real.sin φ := by
  rw [Real.sin_add, Real.sin_sub]; ring

theorem half_current : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six

/-- hertz per microvolt, in MHz -/
theorem one_microvolt : 483.5 < 2 * e / h * 1e-6 / 1e6 ∧ 2 * e / h * 1e-6 / 1e6 < 483.7 := by unfold e h; constructor <;> norm_num

theorem step_ten_gigahertz : 20.67e-6 < h / (2 * e) * 10e9 ∧ h / (2 * e) * 10e9 < 20.68e-6 := by unfold e h; constructor <;> norm_num

theorem ten_volts : 64400 < 10 / (h / (2 * e) * 75e9) ∧ 10 / (h / (2 * e) * 75e9) < 64500 := by unfold e h; constructor <;> norm_num

theorem junction_field : (2.5e-3 : ℝ) < 2.0678e-15 / (1e-5 * 8.2e-8) ∧ (2.0678e-15 : ℝ) / (1e-5 * 8.2e-8) < 2.6e-3 := by constructor <;> norm_num

theorem critical_current : 2.19e-6 < Real.pi * 1.4e-3 / (2 * 1000) ∧ Real.pi * 1.4e-3 / (2 * 1000) < 2.21e-6 := by
  constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]

theorem squid_period : (2.06e-9 : ℝ) < 2.0678e-15 / 1e-6 ∧ (24000 : ℝ) < 5e-5 / (2.0678e-15 / 1e-6) := by constructor <;> norm_num

/-- the volt of 1990 against the true volt, expressed as the constant 2e/h in GHz per volt -/
axiom conventionalConstant : ℝ
axiom conventionalConstant_bar : |conventionalConstant - 483597.9| ≤ 0.4e-6 * 483597.9

theorem conventional_value_within_error_bar : |2 * e / h / 1e9 - 483597.9| ≤ 0.4e-6 * 483597.9 := by
  unfold e h; rw [abs_le]; constructor <;> norm_num

theorem shift_of_2019 : 0.106e-6 < 483597.9 / (2 * e / h / 1e9) - 1 ∧ 483597.9 / (2 * e / h / 1e9) - 1 < 0.107e-6 := by
  unfold e h; constructor <;> norm_num

end

end WikiPhysics.JosephsonEffectBasics
