import Mathlib

/-!
# Larmor precession — נקיפת לרמור

* `precession_x`, `precession_y`: μ_x = m cos ωt, μ_y = −m sin ωt satisfy μ_x' = ω μ_y and μ_y' = −ω μ_x.
* `length_conserved`: m² cos² + m² sin² + μ_z² is constant.
* `period_independent_of_angle`: 2πμ sin θ/(γμB sin θ) = 2π/(γB).
* `larmor_theorem`: with Ω = −qB/(2m) the Coriolis term 2m v Ω cancels q v B (scalar form, v ⟂ B).
* `half_cyclotron`: eB/(2m) is half of eB/m.
* `proton_within_error_bar`: g_p μ_N/h agrees with the recommended proton value (axiom: 42.577478518 ± 0.000000018 MHz/T) within
  0.0001 MHz/T. This is a consistency check: g_p itself is derived from the same measurement.
* `electron_rate`, `magnetometer`, `pulse`, `slice`, `polarisation`, `muon_ring`: the worked numbers (rounded literature values).
-/

namespace WikiPhysics.LarmorPrecessionBasics

noncomputable section

theorem precession_x (m w t : ℝ) : HasDerivAt (fun s => m * Real.cos (w * s)) (w * (-(m * Real.sin (w * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => w * s) w t := by simpa using (hasDerivAt_id t).const_mul w
  have h2 := ((Real.hasDerivAt_cos (w * t)).comp t h1).const_mul m
  convert h2 using 1
  ring

theorem precession_y (m w t : ℝ) : HasDerivAt (fun s => -(m * Real.sin (w * s))) (-(w * (m * Real.cos (w * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => w * s) w t := by simpa using (hasDerivAt_id t).const_mul w
  have h2 := (((Real.hasDerivAt_sin (w * t)).comp t h1).const_mul m).neg
  convert h2 using 1
  ring

theorem length_conserved (m z a : ℝ) : (m * Real.cos a) ^ 2 + (-(m * Real.sin a)) ^ 2 + z ^ 2 = m ^ 2 + z ^ 2 := by
  have h := Real.sin_sq_add_cos_sq a
  linear_combination m ^ 2 * h

theorem period_independent_of_angle (μ s g B : ℝ) (hμ : μ ≠ 0) (hs : s ≠ 0) :
    2 * Real.pi * (μ * s) / (g * B * (μ * s)) = 2 * Real.pi / (g * B) :=
  mul_div_mul_right (2 * Real.pi) (g * B) (mul_ne_zero hμ hs)

theorem larmor_theorem (q B m v : ℝ) (hm : m ≠ 0) : q * v * B + 2 * m * v * (-(q * B) / (2 * m)) = 0 := by
  have h : 2 * m * v * (-(q * B) / (2 * m)) = v * -(q * B) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [h]; ring

theorem half_cyclotron (e B m : ℝ) : e * B / (2 * m) = (e * B / m) / 2 := by
  rw [div_div, mul_comm m 2]

def protonFromG : ℝ := 5.5856946893 * 5.0507837393e-27 / 6.62607015e-34 / 1e6

/-- proton gyromagnetic ratio over 2π, MHz per tesla (recommended value) -/
axiom protonMeasured : ℝ
axiom protonMeasured_bar : |protonMeasured - 42.577478518| ≤ 0.000000018

theorem proton_within_error_bar : |protonFromG - protonMeasured| ≤ 0.0001 := by
  have h := abs_le.mp protonMeasured_bar
  have h1 : (42.57747 : ℝ) < protonFromG := by unfold protonFromG; norm_num
  have h2 : protonFromG < (42.57748 : ℝ) := by unfold protonFromG; norm_num
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem electron_rate : (28024 : ℝ) < 2.00231930436 * 9.2740100783e-24 / 6.62607015e-34 / 1e6 ∧
    (2.00231930436 : ℝ) * 9.2740100783e-24 / 6.62607015e-34 / 1e6 < 28026 := by constructor <;> norm_num

theorem magnetometer : (46.97e-6 : ℝ) < 2000 / 42.577e6 ∧ (2000 : ℝ) / 42.577e6 < 46.98e-6 := by constructor <;> norm_num

theorem pulse : (5.8e-4 : ℝ) < Real.pi / 2 / (2.675e8 * 1e-5) ∧ Real.pi / 2 / (2.675e8 * 1e-5) < (5.9e-4 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem slice : (2128 : ℝ) < 42.577e6 * 0.01 * 0.005 ∧ (42.577e6 : ℝ) * 0.01 * 0.005 < 2130 := by constructor <;> norm_num

theorem polarisation : (4.9e-6 : ℝ) < 2.64e-7 / (2 * 0.0267) ∧ (2.64e-7 : ℝ) / (2 * 0.0267) < 5.0e-6 := by
  constructor <;> norm_num

theorem muon_ring : (228e3 : ℝ) < 0.00116592 * 1.6022e-19 * 1.4513 / (2 * Real.pi * 1.8835e-28) ∧
    0.00116592 * 1.6022e-19 * 1.4513 / (2 * Real.pi * 1.8835e-28) < (230e3 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end

end WikiPhysics.LarmorPrecessionBasics
