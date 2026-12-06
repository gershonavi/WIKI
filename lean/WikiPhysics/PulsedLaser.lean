import WikiPhysics.Basic

/-!
# Pulsed laser (לייזר פולסי)

* **Energy and peak power.** Pulse energy = average power / repetition rate; peak power ≈ energy / duration.
  Ti:sapphire oscillator, 1 W at 80 MHz, 100 fs: 12.5 nJ and 125 kW. Amplifier, 1 mJ in 35 fs:
  between 2.85·10¹⁰ and 2.86·10¹⁰ W.
* **Fourier limit.** For Gaussian pulses Δν·Δt = 2 ln 2/π (FWHM), between 0.441 and 0.442.
  A 10 fs pulse at 800 nm needs Δν = 0.441/10 fs = 44.1 THz, i.e. Δλ = λ²Δν/c between 94.1 and 94.2 nm.
* **Mode-locked repetition rate** c/(2L): L = 1.875 m gives between 79.9 and 80.0 MHz;
  44.1 THz of bandwidth then holds 551 250 longitudinal modes.
* **Thermal relaxation** τ ≈ d²/(4α) in tissue (α = 1.4·10⁻⁷ m²/s): 0.1 mm → between 17.8 and 17.9 ms;
  1 µm (a tattoo-pigment grain) → between 1.78 and 1.79 µs.
-/

namespace WikiPhysics.PulsedLaser

theorem oscillator : (1 : ℝ) / 80e6 = 12.5e-9 ∧ (12.5e-9 : ℝ) / 100e-15 = 125000 := by norm_num

theorem amplifier_peak : (2.85e10 : ℝ) < 1e-3 / 35e-15 ∧ (1e-3 : ℝ) / 35e-15 < 2.86e10 := by norm_num

theorem tbp_gaussian : (0.441 : ℝ) < 2 * Real.log 2 / Real.pi ∧ 2 * Real.log 2 / Real.pi < 0.442 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem bandwidth_10fs : (94.1e-9 : ℝ) < (800e-9) ^ 2 * (0.441 / 10e-15) / c ∧ (800e-9 : ℝ) ^ 2 * (0.441 / 10e-15) / c < 94.2e-9 := by
  unfold c; constructor <;> norm_num

theorem rep_rate : (79.9e6 : ℝ) < c / (2 * 1.875) ∧ c / (2 * 1.875) < 80.0e6 := by
  unfold c; constructor <;> norm_num

theorem mode_count : (4.41e13 : ℝ) / 80e6 = 551250 := by norm_num

theorem thermal_relaxation : (17.8e-3 : ℝ) < (1e-4) ^ 2 / (4 * 1.4e-7) ∧ (1e-4 : ℝ) ^ 2 / (4 * 1.4e-7) < 17.9e-3 ∧
    (1.78e-6 : ℝ) < (1e-6) ^ 2 / (4 * 1.4e-7) ∧ (1e-6 : ℝ) ^ 2 / (4 * 1.4e-7) < 1.79e-6 := by norm_num

end WikiPhysics.PulsedLaser
