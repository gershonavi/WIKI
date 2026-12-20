import WikiPhysics.Basic

/-!
# History of the Big Bang theory — the temperature of the cosmic microwave background

* Experimental axiom: the CMB temperature today, T₀ = 2.72548 ± 0.00057 K
  (Fixsen 2009, ApJ 707, 916, combining COBE/FIRAS with other data). The bar is the stated
  1σ uncertainty.
* Within: the first COBE/FIRAS result (Mather et al. 1990), 2.735 ± 0.06 K, contains every
  temperature allowed by the modern bar; this is a consistency statement between measurements.
* Excluded: Alpher and Herman's 1948 prediction of about 5 K, Gamow's 1956 estimate of about 6 K,
  and Eddington's 1926 "temperature of space", 3.18 K (an estimate for starlight in the Galaxy,
  not a cosmological prediction).
* Worked numbers: the Wien peak frequency of the CMB, the redshift of recombination, the Hubble
  time for H₀ = 67.4 and for Hubble's 500 km/s/Mpc (the "age problem"), the helium mass fraction
  Y = 2x/(1 + x) for n/p = 1/7, and the critical density in protons per cubic metre.
-/

namespace WikiPhysics.HistoryOfTheBigBangTheory

/-- The CMB temperature today, in kelvin. -/
axiom T0 : ℝ
axiom fixsen_2009 : (pm 2.72548 0.00057).mem T0

theorem cobe_1990_within_error_bar : (pm 2.735 0.06).mem T0 := by
  obtain ⟨h1, h2⟩ := fixsen_2009
  change (2.72548 : ℝ) - 0.00057 ≤ T0 at h1
  change T0 ≤ (2.72548 : ℝ) + 0.00057 at h2
  constructor
  · change (2.735 : ℝ) - 0.06 ≤ T0; linarith
  · change T0 ≤ (2.735 : ℝ) + 0.06; linarith

theorem alpher_herman_1948_excluded : ¬ (pm 2.72548 0.00057).mem (5 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem gamow_1956_excluded : ¬ (pm 2.72548 0.00057).mem (6 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem eddington_1926_excluded : ¬ (pm 2.72548 0.00057).mem (3.18 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Wien peak in frequency, ν = 2.821439 k T / h, is between 160.1 and 160.4 GHz. -/
theorem wien_peak : 160.1e9 < 2.821439 * 1.380649e-23 * T0 / 6.62607015e-34 ∧
    2.821439 * 1.380649e-23 * T0 / 6.62607015e-34 < 160.4e9 := by
  obtain ⟨h1, h2⟩ := fixsen_2009
  change (2.72548 : ℝ) - 0.00057 ≤ T0 at h1
  change T0 ≤ (2.72548 : ℝ) + 0.00057 at h2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Recombination at about 3000 K happened at redshift z = 3000/T₀ − 1, between 1099 and 1101. -/
theorem recombination_redshift : 1099 < 3000 / T0 - 1 ∧ 3000 / T0 - 1 < 1101 := by
  obtain ⟨h1, h2⟩ := fixsen_2009
  change (2.72548 : ℝ) - 0.00057 ≤ T0 at h1
  change T0 ≤ (2.72548 : ℝ) + 0.00057 at h2
  have hT : 0 < T0 := by linarith
  constructor
  · have : (1100 : ℝ) < 3000 / T0 := by rw [lt_div_iff₀ hT]; nlinarith
    linarith
  · have : 3000 / T0 < (1102 : ℝ) := by rw [div_lt_iff₀ hT]; nlinarith
    linarith

/-- Hubble time 1/H₀ in billions of years: 977.8 / H₀ (H₀ in km/s/Mpc). -/
def hubbleTime (H : ℚ) : ℚ := 977.8 / H

theorem planck_hubble_time : 14.5 < hubbleTime 67.4 ∧ hubbleTime 67.4 < 14.6 := by
  unfold hubbleTime; constructor <;> norm_num

/-- The age problem: with Hubble's 1929 value, 1/H₀ is shorter than the age of the Earth. -/
theorem hubble_1929_age_problem : hubbleTime 500 < 4.54 := by
  unfold hubbleTime; norm_num

/-- Helium mass fraction Y = 2x/(1 + x): one quarter for n/p = 1/7. -/
theorem helium_quarter : 2 * (1 / 7 : ℚ) / (1 + 1 / 7) = 1 / 4 := by norm_num

/-- Critical density 3H²/(8πG) for H₀ = 67.4 km/s/Mpc is between 5.0 and 5.2 proton masses
per cubic metre. -/
theorem critical_density_protons :
    5.0 * 1.67262e-27 < 3 * (67.4e3 / 3.0856775814913673e22) ^ 2 / (8 * Real.pi * 6.6743e-11) ∧
    3 * (67.4e3 / 3.0856775814913673e22) ^ 2 / (8 * Real.pi * 6.6743e-11) < 5.2 * 1.67262e-27 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 8 * Real.pi * 6.6743e-11 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.HistoryOfTheBigBangTheory
