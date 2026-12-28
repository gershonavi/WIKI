import Mathlib

/-!
# Metric tensor in general relativity — טנזור מטרי (תורת היחסות הכללית)

* `symmetric_components`, `degrees_of_freedom`, `second_derivatives`: counts 10, 2 and 20.
* `rindler`: with C² - S² = 1, the flat interval becomes -ξ² dη² + dξ².
* `earth_h00`, `earth_acceleration`: h₀₀ = 1.39e-9 at the surface of the Earth and c² h₀₀/(2R) = 9.8 m/s².
* `gp_det`, `gp_inverse`: determinant -1 and inverse of the Gullstrand–Painlevé metric (2×2 radial part).
* `gp_light`: null directions are v = 1 - β and v = -1 - β; `gp_horizon`, `gp_quarter`.
* `gp_is_schwarzschild`: dt = dT + β/(1-β²) dr gives the Schwarzschild radial metric.
* `half_deflection`: 2GM/(c² b) at the solar limb is 0.875 to 0.877 arcseconds.
* `deflection_within_error_bar`: the measured γ gives 1.750 to 1.753 arcseconds;
  `general_relativity_allowed`: γ = 1 lies inside the bar; `time_only_excluded`: γ = 0 does not.

Experimental axiom: Cassini 2002, γ - 1 = (2.1 ± 2.3)e-5 (published bar, quoted from memory).
Not proved: the geodesic equation and the light-bending integral; the constants GM, c, R are inputs.
* `thrown_ball`: gk/12 − k²/24 is largest at k = g, so the free-fall law maximises proper time. `gps`: +45.7 and −7.2 µs per day. `static_clock`, `pound_rebka`, `sphere_deficit`: worked numbers.
-/

namespace WikiPhysics.MetricTensorGR

noncomputable section

open Matrix

def c : ℝ := 299792458

theorem symmetric_components (n : ℕ) (h : n = 4) : n * (n + 1) / 2 = 10 := by subst h; norm_num

theorem degrees_of_freedom : 10 - 4 - 4 = 2 := by norm_num

theorem second_derivatives : 10 * 10 - 4 * 20 = 20 := by norm_num

theorem rindler (S C x dx de : ℝ) (h : C ^ 2 - S ^ 2 = 1) :
    -(S * dx + x * C * de) ^ 2 + (C * dx + x * S * de) ^ 2 = -(x ^ 2 * de ^ 2) + dx ^ 2 := by
  linear_combination (dx ^ 2 - x ^ 2 * de ^ 2) * h

theorem earth_h00 : (1.39e-9 : ℝ) < 2 * 3.986e14 / (c ^ 2 * 6.371e6) ∧
    2 * 3.986e14 / (c ^ 2 * 6.371e6) < (1.40e-9 : ℝ) := by
  unfold c; constructor <;> norm_num

theorem earth_acceleration :
    (9.8 : ℝ) < c ^ 2 / 2 * (2 * 3.986e14 / (c ^ 2 * 6.371e6)) / 6.371e6 ∧
    c ^ 2 / 2 * (2 * 3.986e14 / (c ^ 2 * 6.371e6)) / 6.371e6 < (9.83 : ℝ) := by
  unfold c; constructor <;> norm_num

/-- radial Gullstrand–Painlevé metric -/
def gp (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 - b ^ 2), b; b, 1]

def gpInv (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-1, b; b, 1 - b ^ 2]

theorem gp_det (b : ℝ) : (gp b).det = -1 := by
  unfold gp; rw [Matrix.det_fin_two_of]; ring

theorem gp_inverse (b : ℝ) : gp b * gpInv b = 1 := by
  unfold gp gpInv
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem gp_light (b v : ℝ) : -(1 - b ^ 2) + 2 * b * v + v ^ 2 = 0 ↔ v = 1 - b ∨ v = -1 - b := by
  have e : -(1 - b ^ 2) + 2 * b * v + v ^ 2 = (v - (1 - b)) * (v - (-1 - b)) := by ring
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem gp_horizon : (1 : ℝ) - 1 = 0 := by norm_num

/-- at r = 4 r_s the speed β is 1/2 -/
theorem gp_quarter : ((1 : ℝ) / 2) ^ 2 = 1 / 4 ∧ (1 : ℝ) - 1 / 2 = 0.5 ∧ (-1 : ℝ) - 1 / 2 = -1.5 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem gp_is_schwarzschild (b dT dr : ℝ) (h : 1 - b ^ 2 ≠ 0) :
    -(1 - b ^ 2) * (dT + b / (1 - b ^ 2) * dr) ^ 2
      + 2 * b * (dT + b / (1 - b ^ 2) * dr) * dr + dr ^ 2
    = -(1 - b ^ 2) * dT ^ 2 + dr ^ 2 / (1 - b ^ 2) := by
  field_simp
  ring

/-- 2GM/(c² b) at the solar limb, in arcseconds -/
def halfDeflection : ℝ := 2 * 1.32712e20 / (c ^ 2 * 6.957e8) * 206264.8

theorem half_deflection : (0.8755 : ℝ) < halfDeflection ∧ halfDeflection < (0.8757 : ℝ) := by
  unfold halfDeflection c; constructor <;> norm_num

axiom gammaPPN : ℝ
/-- Cassini measurement of the spatial-curvature parameter; published bar -/
axiom gammaPPN_bar : |gammaPPN - 1 - 2.1e-5| ≤ 2.3e-5

theorem general_relativity_allowed : |(1 : ℝ) - 1 - 2.1e-5| ≤ 2.3e-5 := by
  rw [abs_le]; constructor <;> norm_num

theorem time_only_excluded : gammaPPN ≠ 0 := by
  intro h
  have b := abs_le.mp gammaPPN_bar
  rw [h] at b
  linarith [b.1]

theorem deflection_within_error_bar : (1.750 : ℝ) < (1 + gammaPPN) * halfDeflection ∧
    (1 + gammaPPN) * halfDeflection < (1.753 : ℝ) := by
  have b := abs_le.mp gammaPPN_bar
  obtain ⟨l, u⟩ := half_deflection
  have g1 : (1.99999 : ℝ) ≤ 1 + gammaPPN := by linarith [b.1]
  have g2 : 1 + gammaPPN ≤ (2.0001 : ℝ) := by linarith [b.2]
  constructor <;> nlinarith

theorem ligo_arm : (1e-21 : ℝ) * 4000 = 4e-18 ∧ (4e-18 : ℝ) < 0.84e-15 / 100 := by
  constructor <;> norm_num

theorem thrown_ball (g k : ℝ) : g * k / 12 - k ^ 2 / 24 ≤ g * g / 12 - g ^ 2 / 24 := by nlinarith [sq_nonneg (k - g)]

theorem thrown_ball_unique (g k : ℝ) (h : g * k / 12 - k ^ 2 / 24 = g * g / 12 - g ^ 2 / 24) : k = g := by
  have : (k - g) ^ 2 = 0 := by linarith [show (k - g) ^ 2 = k ^ 2 - 2 * (g * k) + g ^ 2 by ring]
  have h2 : k - g = 0 := by simpa using this
  linarith

theorem gps_height : |(3.986e14 / c ^ 2 * (1 / 6.371e6 - 1 / 2.6561e7) * 86400 * 1e6 : ℝ) - 45.7| < 0.1 := by
  unfold c; rw [abs_lt]; constructor <;> norm_num

theorem gps_speed : |(3.986e14 / 2.6561e7 / (2 * c ^ 2) * 86400 * 1e6 : ℝ) - 7.2| < 0.05 := by
  unfold c; rw [abs_lt]; constructor <;> norm_num

theorem static_clock : (0.866 : ℝ) ^ 2 < 1 - 1 / 4 ∧ 1 - 1 / 4 < (0.8661 : ℝ) ^ 2 := by constructor <;> norm_num

theorem pound_rebka : |(9.81 * 22.5 / c ^ 2 * 1e15 : ℝ) - 2.46| < 0.01 := by unfold c; rw [abs_lt]; constructor <;> norm_num

theorem sphere_deficit : |((1000 / 6371) ^ 2 / 6 : ℝ) - 0.0041| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.MetricTensorGR
