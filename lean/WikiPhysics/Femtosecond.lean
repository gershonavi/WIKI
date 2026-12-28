import Mathlib

/-!
# Femtosecond — פמטו-שנייה

* `green_period`, `hydrogen_period`: periods from wavelength and wavenumbers.
* `mass_stiffness`: 126·3.3 lies between 20² and 21².
* `time_bandwidth`: the Gaussian widths 2s/r and (2/π) r s, with s² = ln 2/2 and r = √a, multiply to
  2 ln 2/π, independent of a; `time_bandwidth_value`: between 0.441 and 0.442.
* `bandwidth_10fs`: 44.1 THz, i.e. 94 nm at 800 nm.
* `stretch`: 4 ln 2·36/100 lies between 0.99 and 1.00.
* `mirror_delay`: a micrometre of mirror travel is 6.6 to 6.7 fs.
* `year_ratio`: 10¹⁵ s is 31.6 to 31.7 million years.
* `iodine_within_error_bar`: the measured wavenumber gives a period of 155.4 to 155.6 fs.

Experimental axiom: vibrational constant of ground-state I₂, 214.5 cm⁻¹, from memory. The bar ±0.1
is ours (rounding), not a published error.
-/

namespace WikiPhysics.Femtosecond

noncomputable section

open Real

def c : ℝ := 299792458

theorem green_period : (1.66e-15 : ℝ) < 500e-9 / c ∧ 500e-9 / c < (1.67e-15 : ℝ) := by
  unfold c; constructor <;> norm_num

theorem hydrogen_period : (7.5e-15 : ℝ) < 1 / (100 * c * 4401) ∧
    1 / (100 * c * 4401) < (7.6e-15 : ℝ) := by unfold c; constructor <;> norm_num

theorem mass_stiffness : (20 : ℝ) ^ 2 < 126 * 3.3 ∧ (126 : ℝ) * 3.3 < 21 ^ 2 := by
  constructor <;> norm_num

theorem time_bandwidth (r s : ℝ) (hr : r ≠ 0) (hs : s ^ 2 = Real.log 2 / 2) :
    (2 * s / r) * (2 / π * r * s) = 2 * Real.log 2 / π := by
  have hp := Real.pi_ne_zero
  have e : (2 * s / r) * (2 / π * r * s) = 4 * s ^ 2 / π * (r / r) := by ring
  rw [e, div_self hr, hs]
  ring

theorem time_bandwidth_value : (0.441 : ℝ) < 2 * Real.log 2 / π ∧
    2 * Real.log 2 / π < (0.442 : ℝ) := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

theorem bandwidth_10fs : (94e-9 : ℝ) < (800e-9) ^ 2 / c * (0.441 / 10e-15) ∧
    (800e-9) ^ 2 / c * (0.441 / 10e-15) < (95e-9 : ℝ) := by unfold c; constructor <;> norm_num

theorem stretch : (0.99 : ℝ) < 4 * Real.log 2 * 36 / 100 ∧
    4 * Real.log 2 * 36 / 100 < (1.00 : ℝ) := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor <;> linarith

theorem mirror_delay : (6.6e-15 : ℝ) < 2e-6 / c ∧ 2e-6 / c < (6.7e-15 : ℝ) := by
  unfold c; constructor <;> norm_num

theorem year_ratio : (31.6e6 : ℝ) < 1e15 / 3.15576e7 ∧ 1e15 / 3.15576e7 < (31.7e6 : ℝ) := by
  constructor <;> norm_num

axiom wI2 : ℝ
/-- vibrational wavenumber of I₂ in cm⁻¹; our bar -/
axiom wI2_bar : |wI2 - 214.5| ≤ 0.1

theorem iodine_within_error_bar : (155.4e-15 : ℝ) < 1 / (100 * c * wI2) ∧
    1 / (100 * c * wI2) < (155.6e-15 : ℝ) := by
  have b := abs_le.mp wI2_bar
  have l : (214.4 : ℝ) ≤ wI2 := by linarith [b.1]
  have u : wI2 ≤ (214.6 : ℝ) := by linarith [b.2]
  have q : 0 < wI2 := by linarith
  have p : 0 < 100 * c * wI2 := by unfold c; positivity
  constructor
  · rw [lt_div_iff₀ p]; unfold c; linarith
  · rw [div_lt_iff₀ p]; unfold c; linarith

end

end WikiPhysics.Femtosecond
