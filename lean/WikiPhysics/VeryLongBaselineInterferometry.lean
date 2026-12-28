import Mathlib

/-!
# Very-long-baseline interferometry — אינטרפרומטריה בבסיס ארוך מאוד

* `eht_resolution`: 1.3 mm over 10 700 km is 24.9 to 25.2 microarcseconds (1 rad = 206264.8″).
* `fringe_rate`: B Ω ν / c for 6000 km and 8.4 GHz lies between 12.2 and 12.3 kHz.
* `closure_phase`: station errors cancel in the sum around a triangle; `closure_example` checks numbers.
* `baseline_count`, `closure_count`: 28 baselines and 21 independent closure phases for 8 stations.
* `clock_phase`: 1e-14 stability over 10 s at 230 GHz is 0.023 of a cycle.
* `brightness_temperature`: 1 Jy on 10⁷ m gives 3.1e10 to 3.3e10 K, using bounds on log 2 and π.
* `gamma_within_error_bar`: general relativity's γ = 1 lies in the measured interval;
  `newton_excluded`: γ = 0 does not.
* `solar_limb_deflection`: (1+γ)/2 · 4GM/(c²R) lies between 1.748 and 1.753 arcseconds.

Experimental axiom: γ = 0.99983 ± 0.00045 (Shapiro, Davis, Lebach, Gregory, PRL 2004, published
standard error, quoted from memory). Physical constants are rounded inputs.
-/

namespace WikiPhysics.VeryLongBaselineInterferometry

noncomputable section

open Real

theorem eht_resolution : (24.9 : ℝ) < 1.3e-3 / 1.07e7 * 206264.8 * 1e6 ∧
    1.3e-3 / 1.07e7 * 206264.8 * 1e6 < (25.2 : ℝ) := by constructor <;> norm_num

theorem max_delay : (0.0200 : ℝ) < 6e6 / 299792458 ∧ 6e6 / 299792458 < (0.0201 : ℝ) := by
  constructor <;> norm_num

theorem fringe_rate : (12200 : ℝ) < 6e6 * 7.292e-5 / 299792458 * 8.4e9 ∧
    6e6 * 7.292e-5 / 299792458 * 8.4e9 < (12300 : ℝ) := by constructor <;> norm_num

/-- measured phases p_ij = t_ij + e_i − e_j; the errors cancel around the triangle -/
theorem closure_phase (t12 t23 t31 e1 e2 e3 : ℝ) :
    (t12 + e1 - e2) + (t23 + e2 - e3) + (t31 + e3 - e1) = t12 + t23 + t31 := by ring

theorem closure_example : (10 + 100 - (-40) = (150 : ℤ)) ∧ (20 + (-40) - 70 = (-90 : ℤ)) ∧
    (-5 + 70 - 100 = (-35 : ℤ)) ∧ (150 + (-90) + (-35) = (25 : ℤ)) := by norm_num

theorem baseline_count : 8 * 7 / 2 = 28 := by norm_num

theorem closure_count : 7 * 6 / 2 = 21 := by norm_num

theorem clock_phase : (1e-14 : ℝ) * 10 * 230e9 = 0.023 := by norm_num

/-- brightness temperature 2 ln2/π · S B²/k in kelvin for S = 1e-26, B = 1e7 -/
def Tb : ℝ := 2 * Real.log 2 / π * (1e-26 * (1e7) ^ 2 / 1.380649e-23)

theorem brightness_temperature : (3.1e10 : ℝ) < Tb ∧ Tb < (3.3e10 : ℝ) := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have c := Real.pi_gt_d4
  have d := Real.pi_lt_d4
  have p := Real.pi_pos
  have l : (0.441 : ℝ) < 2 * Real.log 2 / π := by rw [lt_div_iff₀ p]; linarith
  have u : 2 * Real.log 2 / π < (0.442 : ℝ) := by rw [div_lt_iff₀ p]; linarith
  unfold Tb
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_right l (by norm_num)); norm_num
  · refine lt_trans (mul_lt_mul_of_pos_right u (by norm_num)) ?_; norm_num

axiom gam : ℝ
/-- Shapiro et al. 2004: 0.99983 ± 0.00045 -/
axiom gam_bar : |gam - 0.99983| ≤ 0.00045

theorem gamma_within_error_bar : |(1 : ℝ) - 0.99983| ≤ 0.00045 := by
  rw [abs_le]; constructor <;> norm_num

theorem newton_excluded : gam ≠ 0 := by
  intro h
  have b := (abs_le.mp gam_bar).1
  rw [h] at b; norm_num at b

/-- deflection at the solar limb in arcseconds: 4GM/c² = 5906.7 m, R = 6.957e8 m -/
def limb : ℝ := (1 + gam) / 2 * (5906.7 / 6.957e8 * 206264.8)

theorem solar_limb_deflection : (1.748 : ℝ) < limb ∧ limb < (1.753 : ℝ) := by
  have b := abs_le.mp gam_bar
  have l : (0.9996 : ℝ) < (1 + gam) / 2 := by linarith [b.1]
  have u : (1 + gam) / 2 < (1.0002 : ℝ) := by linarith [b.2]
  unfold limb
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_right l (by norm_num)); norm_num
  · refine lt_trans (mul_lt_mul_of_pos_right u (by norm_num)) ?_; norm_num

end

end WikiPhysics.VeryLongBaselineInterferometry
