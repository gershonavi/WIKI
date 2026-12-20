import WikiPhysics.Basic

/-!
# History of radio — the speed of radio waves measured with a microwave cavity

* Experimental axiom: Essen's 1950 cavity-resonator value of the speed of light,
  299,792.5 ± 3.0 km/s (Proc. R. Soc. A 204, 260). The ± 3.0 km/s is Essen's own stated
  uncertainty, a measured error bar.
* Within: the speed of light as defined today, 299,792.458 km/s, and the earlier
  Essen & Gordon-Smith (1948) cavity value, 299,792 km/s.
* Excluded: Birge's 1941 recommended optical value, 299,776 km/s, and even the upper edge
  of its own ±4 km/s bar.
* Worked numbers: λ = c/f, the radio horizon √(2Rh) for Marconi's 150 m kite antenna,
  the critical frequency of the ionosphere, LC tuning of an AM receiver, the AM sideband
  power fraction, Carson's FM bandwidth, the superheterodyne image frequency and the
  bandwidth of Morse code at 10 words per minute.
-/

namespace WikiPhysics.HistoryOfRadio

/-- The speed of electromagnetic waves, in km/s. -/
axiom cRadio : ℝ
axiom essen_1950 : (pm 299792.5 3.0).mem cRadio

/-- The defined value of the speed of light (since 1983), in km/s. -/
def cDefined : ℝ := 299792.458

theorem defined_within_error_bar : (pm 299792.5 3.0).mem cDefined := by
  unfold cDefined; constructor <;> norm_num

theorem gordon_smith_1948_within_error_bar : (pm 299792.5 3.0).mem (299792 : ℝ) := by
  constructor <;> norm_num

theorem birge_1941_excluded : ¬ (pm 299792.5 3.0).mem (299776 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Even the top of Birge's ±4 km/s bar lies below the bottom of Essen's bar. -/
theorem birge_upper_edge_excluded : ¬ (pm 299792.5 3.0).mem (299776 + 4 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- The measured speed is larger than Birge's value by more than 12 km/s. -/
theorem measured_exceeds_birge : 299776 + 12 < cRadio := by
  obtain ⟨h, _⟩ := essen_1950
  change (299792.5 : ℝ) - 3.0 ≤ cRadio at h
  linarith

/-- The wavelength of an FM station at 100 MHz lies between 2.99 and 3.00 m (c in m/s). -/
theorem fm_wavelength : (2.99 : ℝ) < 299792458 / 100e6 ∧ (299792458 : ℝ) / 100e6 < 3.00 := by
  constructor <;> norm_num

/-- PCGG's 670 m wavelength corresponds to a frequency between 447 and 448 kHz. -/
theorem pcgg_frequency : (447 : ℝ) < 299792.458 / 670 ∧ (299792.458 : ℝ) / 670 < 448 := by
  constructor <;> norm_num

/-- A quarter-wave antenna for 1 MHz (AM) is about 75 m long. -/
theorem quarter_wave_am : (74.9 : ℝ) < 299792458 / 1e6 / 4 ∧ (299792458 : ℝ) / 1e6 / 4 < 75 := by
  constructor <;> norm_num

/-- Distance to the horizon from height h (in m), with Earth's radius 6,371 km. -/
noncomputable def horizon (h : ℝ) : ℝ := Real.sqrt (2 * 6371000 * h)

/-- Marconi's 150 m kite antenna sees only about 43.7 km to the horizon. -/
theorem kite_horizon : 43700 < horizon 150 ∧ horizon 150 < 43720 := by
  unfold horizon
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- So a straight line of sight falls short of the 3,500 km to Newfoundland by a factor above 80. -/
theorem line_of_sight_too_short : 80 * horizon 150 < 3500000 := by
  have := kite_horizon.2; linarith

/-- Critical (plasma) frequency f_p = √(80.6 N) Hz for an electron density N per m³. -/
noncomputable def plasmaFreq (N : ℝ) : ℝ := Real.sqrt (80.6 * N)

/-- For N = 10¹² m⁻³ the critical frequency is between 8.97 and 8.98 MHz. -/
theorem f_layer_critical : 8.97e6 < plasmaFreq 1e12 ∧ plasmaFreq 1e12 < 8.98e6 := by
  unfold plasmaFreq
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Resonant frequency of an LC circuit. -/
noncomputable def fLC (L C : ℝ) : ℝ := 1 / (2 * Real.pi * Real.sqrt (L * C))

/-- 240 μH with 365 pF tunes to between 537 and 539 kHz: the bottom of the AM band. -/
theorem lc_bottom_of_band : 537000 < fLC 240e-6 365e-12 ∧ fLC 240e-6 365e-12 < 539000 := by
  have hs1 : (2.959e-7 : ℝ) < Real.sqrt (240e-6 * 365e-12) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have hs2 : Real.sqrt (240e-6 * 365e-12) < (2.96e-7 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 := Real.sqrt_nonneg (240e-6 * 365e-12 : ℝ)
  have hpos : 0 < 2 * Real.pi * Real.sqrt (240e-6 * 365e-12 : ℝ) := by
    have : (0 : ℝ) < Real.sqrt (240e-6 * 365e-12) := by linarith
    positivity
  unfold fLC
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith [mul_lt_mul'' hp2 hs2 Real.pi_pos.le hs0]
  · rw [div_lt_iff₀ hpos]
    nlinarith [mul_lt_mul'' hp1 hs1 (by norm_num) (by norm_num)]

/-- In AM with modulation index m the sidebands carry (m²/2)/(1 + m²/2) of the power:
one third at m = 1. -/
theorem am_sideband_fraction : ((1 : ℝ) ^ 2 / 2) / (1 + 1 ^ 2 / 2) = 1 / 3 := by norm_num

/-- Carson's rule for broadcast FM: 2(Δf + f_m) with Δf = 75 kHz and f_m = 15 kHz. -/
theorem carson_fm : 2 * ((75 : ℕ) + 15) = 180 := by norm_num

/-- Superheterodyne with a 455 kHz IF tuned to 1,000 kHz: local oscillator at 1,455 kHz,
image at 1,910 kHz. -/
theorem superhet_image : (1000 : ℕ) + 455 = 1455 ∧ 1455 + 455 = 1910 := by norm_num

/-- Morse at 10 words per minute ("PARIS" = 50 units): 25/3 units per second, and with
five harmonics a bandwidth of 125/3 ≈ 41.7 Hz. -/
theorem morse_bandwidth : (50 : ℚ) * 10 / 60 = 25 / 3 ∧ 5 * ((50 : ℚ) * 10 / 60) = 125 / 3 := by
  constructor <;> norm_num

end WikiPhysics.HistoryOfRadio
