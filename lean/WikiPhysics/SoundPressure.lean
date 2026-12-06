import WikiPhysics.Basic

/-!
# Sound pressure — worked numbers

* levels: L = 20 log₁₀(p / 20 μPa); 120 dB ↔ 20 Pa, 100 dB ↔ 2 Pa, 80 dB ↔ 0.2 Pa (p = p₀·10^{L/20});
* plane wave: p = ρc·v, intensity I = p²/(ρc) with ρc ≈ 413 Pa·s/m (air, 20 °C);
* the threshold of hearing at 1 kHz: displacement amplitude p/(ωρc) ≈ 7.7 × 10⁻¹² m;
* inverse-distance law and incoherent addition (p² adds);
* the largest undistorted wave: 1 atm peak = 71.6 kPa RMS;
* the adiabatic speed of sound √(γRT/M) (γ = 1.4) against Wong's measurement; Newton's isothermal
  value √(RT/M) is excluded.
-/

namespace WikiPhysics.SoundPressure

/-- p = p₀ · 10^{L/20} for whole multiples of 20 dB. -/
theorem p120 : (2e-5 : ℝ) * 10 ^ 6 = 20 := by norm_num
theorem p100 : (2e-5 : ℝ) * 10 ^ 5 = 2 := by norm_num
theorem p80 : (2e-5 : ℝ) * 10 ^ 4 = 0.2 := by norm_num

/-- Intensity of a 1 Pa plane wave: 1/413.2 ∈ (2.42, 2.43) mW/m². -/
theorem intensity_1Pa : (2.42e-3 : ℝ) < 1 / 413.2 ∧ (1 : ℝ) / 413.2 < 2.43e-3 := by
  constructor <;> norm_num

/-- Intensity at the reference pressure: (2·10⁻⁵)²/413.2 ∈ (0.96, 0.97) × 10⁻¹² W/m² ≈ I₀. -/
theorem intensity_ref : (0.96e-12 : ℝ) < (2e-5) ^ 2 / 413.2 ∧ (2e-5 : ℝ) ^ 2 / 413.2 < 0.97e-12 := by
  constructor <;> norm_num

/-- Displacement amplitude at threshold, p/(2πfρc) with f = 1 kHz: ∈ (7.6, 7.8) × 10⁻¹² m. -/
theorem threshold_displacement :
    (7.6e-12 : ℝ) < 2e-5 / (2 * Real.pi * 1000 * 413.2) ∧
    2e-5 / (2 * Real.pi * 1000 * 413.2) < (7.8e-12 : ℝ) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hpos : (0 : ℝ) < 2 * Real.pi * 1000 * 413.2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Inverse-distance law: p(r₂) = p(r₁)·r₁/r₂; doubling the distance halves p (−6 dB). -/
theorem inverse_distance (p1 r1 : ℝ) (hr : r1 ≠ 0) : p1 * r1 / (2 * r1) = p1 / 2 := by
  field_simp

/-- Incoherent sources add in p²: two equal sources double p² (+3 dB). -/
theorem incoherent_two (p : ℝ) : p ^ 2 + p ^ 2 = 2 * p ^ 2 := by ring

/-- 1 atm peak → RMS 101325/√2 ∈ (71647, 71648) Pa. -/
theorem atm_rms (s : ℝ) (h1 : 1.41421356 < s) (h2 : s < 1.41421357) :
    (71647 : ℝ) < 101325 / s ∧ 101325 / s < 71648 := by
  have hs : 0 < s := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-! ## Adiabatic vs isothermal speed of sound -/

/-- c² = γRT/M for dry air (M = 0.028965 kg/mol) at 0 °C. -/
noncomputable def c2 (γ : ℝ) : ℝ := γ * R * 273.15 / 0.028965

/-- Wong (1986): speed of sound in dry air at 0 °C = 331.29 ± 0.04 m/s. -/
axiom cSound : ℝ
axiom cSound_measured : (pm 331.29 0.04).mem cSound

theorem adiabatic_within_error_bar : (pm 331.29 0.04).mem (Real.sqrt (c2 1.4)) := by
  have hc : (109726.6 : ℝ) < c2 1.4 ∧ c2 1.4 < 109779.5 := by
    unfold c2 R kB NA; constructor <;> norm_num
  obtain ⟨h1, h2⟩ := hc
  constructor
  · change (331.29 : ℝ) - 0.04 ≤ _
    exact ((Real.lt_sqrt (by norm_num)).mpr (by nlinarith)).le
  · change _ ≤ (331.29 : ℝ) + 0.04
    exact ((Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)).le

/-- Newton's isothermal value (γ = 1): √(RT/M) < 281 m/s, excluded. -/
theorem isothermal_excluded : ¬ (pm 331.29 0.04).mem (Real.sqrt (c2 1)) := by
  have hc : c2 1 < 281 ^ 2 := by unfold c2 R kB NA; norm_num
  have hlt : Real.sqrt (c2 1) < 281 := (Real.sqrt_lt' (by norm_num)).mpr hc
  rintro ⟨h1, _⟩
  change (331.29 : ℝ) - 0.04 ≤ _ at h1
  linarith

end WikiPhysics.SoundPressure
