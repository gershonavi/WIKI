import WikiPhysics.Basic

/-!
# Acoustic Doppler velocimetry (ADV)

* Experimental axiom: the speed of sound in pure water at 20 °C and atmospheric pressure,
  c = 1482.36 ± 0.015 m/s (Del Grosso & Mader, J. Acoust. Soc. Am. 52, 1442 (1972); the
  quoted accuracy of their measurements is ±0.015 m/s). An ADV converts Doppler shifts into
  velocities with this c.
* Within: the Doppler shift of one receiver of a 10 MHz bistatic ADV (receiver 30° off the
  transmit axis) for a horizontal velocity of 0.30 m/s, f₀·u·sin 30°/c = 1.5·10⁶/c Hz, lies in
  1011.90 ± 0.05 Hz for every c in the bar. This is a propagation of the error bar, not an
  independent theory check. The Del Grosso–Mader polynomial itself, evaluated at 20 °C, gives
  1482.3585 m/s, inside the bar (a consistency check of the fit, not an independent test).
* Excluded: the oceanographic default 1500 m/s and the round value 1480 m/s.
* Calculations: sampling-volume size, velocity recovered from two receivers, ratio of
  horizontal to vertical noise, ambiguity velocity, frozen-turbulence spacing, bias from a
  wrong sound speed, universal threshold.
-/

namespace WikiPhysics.AcousticDopplerVelocimetry

/-- Speed of sound in pure water at 20 °C, m/s. -/
axiom cWater : ℝ
/-- Del Grosso & Mader (1972): 1482.36 ± 0.015 m/s at 20 °C. -/
axiom delGrosso_bar : (pm 1482.36 0.015).mem cWater

/-- One receiver's Doppler shift, 10⁷ Hz · 0.30 m/s · sin 30° / c, is 1011.90 ± 0.05 Hz for every
`c` in the bar (propagation of the bar). -/
theorem doppler_shift_within_error_bar (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    (pm 1011.90 0.05).mem (1e7 * 0.30 * 0.5 / c) := by
  unfold pm Bar.mem at *
  obtain ⟨h1, h2⟩ := hc
  have hpos : (0:ℝ) < c := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem measured_value_within : (pm 1011.90 0.05).mem (1e7 * 0.30 * 0.5 / cWater) :=
  doppler_shift_within_error_bar cWater delGrosso_bar

/-- The Del Grosso–Mader polynomial at t = 20 °C (consistency check of the fit). -/
theorem polynomial_within_error_bar :
    (pm 1482.36 0.015).mem (1402.388 + 5.03830 * 20 - 5.81090e-2 * 20 ^ 2 + 3.3432e-4 * 20 ^ 3
      - 1.47797e-6 * 20 ^ 4 + 3.1419e-9 * 20 ^ 5) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem ocean_default_excluded : ¬ (pm 1482.36 0.015).mem (1500 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_1480_excluded : ¬ (pm 1482.36 0.015).mem (1480 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Sampling volume: cylinder 6 mm across and 9 mm high, π·3²·9 mm³, between 254.4 and 254.6 mm³. -/
theorem sampling_volume (p : ℝ) (hp : 3.141 < p ∧ p < 3.142) :
    254.4 < p * 3 ^ 2 * 9 ∧ p * 3 ^ 2 * 9 < 254.6 := by
  obtain ⟨h1, h2⟩ := hp; constructor <;> nlinarith

/-- Two receivers at ±30° measure Δf₂ − Δf₁ = 2023.8 Hz; u = c(Δf₂ − Δf₁)/f₀ ≈ 0.3000 m/s. -/
theorem u_from_two_receivers :
    0.29999 < 1482.36 * 2023.8 / (1e7 : ℝ) ∧ 1482.36 * 2023.8 / (1e7 : ℝ) < 0.30001 := by
  constructor <;> norm_num

/-- Ratio of horizontal to vertical noise, (1 + cos 30°)/sin 30° with cos 30° = 0.8660: 3.732. -/
theorem noise_ratio : (1 + 0.8660 : ℝ) / 0.5 = 3.732 := by norm_num

/-- Ambiguity velocity c/(4 f₀ τ) for f₀ = 10 MHz, τ = 0.1 ms: 0.37059 m/s. -/
theorem ambiguity_velocity : (1482.36 : ℝ) / (4 * 1e7 * 1e-4) = 0.37059 := by norm_num

/-- Frozen turbulence: at U = 0.30 m/s and 50 Hz, successive samples are 6 mm apart. -/
theorem taylor_spacing : (0.30 : ℝ) / 50 = 0.006 := by norm_num

/-- Using 1500 m/s instead of 1482.36 m/s inflates every velocity by 1.19 %. -/
theorem wrong_c_bias : (1.0118 : ℝ) < 1500 / 1482.36 ∧ (1500 / 1482.36 : ℝ) < 1.0120 := by
  constructor <;> norm_num

/-- Universal threshold for n = 2000: λ = √(2 ln 2000) ≈ 3.899; its square 15.202 ≈ 2·7.601. -/
theorem threshold_square : (3.899 : ℝ) ^ 2 = 15.202201 := by norm_num

end WikiPhysics.AcousticDopplerVelocimetry
