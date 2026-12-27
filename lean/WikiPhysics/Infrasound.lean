import Mathlib

/-!
# Infrasound (תת-קול)

What is checked (worked examples of the article):
* `wavelengths`: `λ = c/f` with `c = 343 m/s` is 17.15 m at 20 Hz and 3430 m at 0.1 Hz.
* `classical_absorption`: the Stokes–Kirchhoff coefficient
  `A = 2π²/(ρc³)·(4μ/3 + (γ−1)κ/c_p)` for air lies between 1.39e-11 and 1.41e-11 s²/m, so that
  `α = A f²` (Np/m).
* `absorption_ratio`: `α(1 Hz)/α(10 kHz) = 10⁻⁸` (the `f²` law).
* `absorption_1Hz_dBkm`: at 1 Hz the classical absorption is below 1.3e-7 dB/km, and
  `absorption_10kHz_dBkm`: at 10 kHz it is above 12 dB/km.
* `radiation_efficiency`: `(ka)²` for a 0.1 m source at 10 Hz lies between 3.35e-4 and 3.36e-4.
* `sound_speed_288`, `sound_speed_270`: `√(γRT/M)` for dry air lies between 340.2 and 340.3 m/s at
  288 K and between 329.4 and 329.5 m/s at 270 K.
* `ducting_cosine`: with a 50 m/s stratospheric wind, `c₀/c_eff` lies between 0.896 and 0.898.
* `microbarom_band`: `2/T` for ocean-wave periods `T` between 8 and 12 s lies in `[1/6, 1/4]`.
* `microbarom_within_error_bar`.

**Experimental axiom (our bar).** `microbarom_measured`: the microbarom spectral peak lies between
0.15 and 0.25 Hz. The observed peak is "near 0.2 Hz" (period about five seconds); the bar is ours.
The theory input is the frequency doubling `f_mb = 2 f_wave` (Longuet-Higgins) with typical swell
periods of 8–12 s (input, not derived).
Air properties (ρ, μ, κ, c_p, molar mass) are inputs.
Not checked: the derivation of the absorption formula, ray tracing in a real atmosphere, the
second-order wave theory, and the figure.
-/

namespace WikiPhysics.Infrasound

noncomputable section

theorem wavelengths : (343 : ℝ) / 20 = 17.15 ∧ (343 : ℝ) / 0.1 = 3430 := by
  constructor <;> norm_num

/-- Stokes–Kirchhoff coefficient without the factor `π²`. -/
def A0 : ℝ := 2 / (1.2 * 343 ^ 3) * (4 * 1.81e-5 / 3 + (1.4 - 1) * 0.0257 / 1005)

theorem classical_absorption : (1.39e-11 : ℝ) < A0 * Real.pi ^ 2 ∧ A0 * Real.pi ^ 2 < 1.41e-11 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  have hA : (1.419e-12 : ℝ) < A0 ∧ A0 < 1.4195e-12 := by unfold A0; constructor <;> norm_num
  have l := mul_lt_mul'' hA.1 p1 (by norm_num) (by norm_num)
  have u := mul_lt_mul'' hA.2 p2 (by linarith [hA.1]) (by positivity)
  constructor
  · calc (1.39e-11 : ℝ) < 1.419e-12 * 3.1415 ^ 2 := by norm_num
      _ < _ := l
  · calc A0 * Real.pi ^ 2 < 1.4195e-12 * 3.1416 ^ 2 := u
      _ < 1.41e-11 := by norm_num

theorem absorption_ratio (A : ℝ) (hA : A ≠ 0) : A * 1 ^ 2 / (A * (1e4 : ℝ) ^ 2) = 1e-8 := by
  first | (field_simp; norm_num) | field_simp | (rw [div_eq_iff (by positivity)]; ring)

theorem absorption_1Hz_dBkm : (1.41e-11 : ℝ) * 1 ^ 2 * 8.686 * 1000 < 1.3e-7 := by norm_num

theorem absorption_10kHz_dBkm : (12 : ℝ) < 1.39e-11 * (1e4) ^ 2 * 8.686 * 1000 := by norm_num

theorem radiation_efficiency :
    (3.35e-4 : ℝ) < (2 * Real.pi * 10 * 0.1 / 343) ^ 2 ∧ (2 * Real.pi * 10 * 0.1 / 343) ^ 2 < 3.36e-4 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e : (2 * Real.pi * 10 * 0.1 / 343) ^ 2 = Real.pi ^ 2 * (4 / 343 ^ 2) := by ring
  have p1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  rw [e]
  constructor <;> nlinarith

def Rgas : ℝ := 8.314462618
def Mair : ℝ := 0.0289647

theorem sound_speed_288 :
    (340.2 : ℝ) < Real.sqrt (1.4 * Rgas * 288 / Mair) ∧ Real.sqrt (1.4 * Rgas * 288 / Mair) < 340.3 := by
  unfold Rgas Mair
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sound_speed_270 :
    (329.4 : ℝ) < Real.sqrt (1.4 * Rgas * 270 / Mair) ∧ Real.sqrt (1.4 * Rgas * 270 / Mair) < 329.5 := by
  unfold Rgas Mair
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem ducting_cosine :
    (0.896 : ℝ) < Real.sqrt (1.4 * Rgas * 288 / Mair) / (Real.sqrt (1.4 * Rgas * 270 / Mair) + 50) ∧
      Real.sqrt (1.4 * Rgas * 288 / Mair) / (Real.sqrt (1.4 * Rgas * 270 / Mair) + 50) < 0.898 := by
  have a := sound_speed_288
  have b := sound_speed_270
  have hp : (0 : ℝ) < Real.sqrt (1.4 * Rgas * 270 / Mair) + 50 := by linarith [b.1]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith [a.1, b.2]
  · rw [div_lt_iff₀ hp]; nlinarith [a.2, b.1]

theorem microbarom_band (T : ℝ) (h1 : 8 ≤ T) (h2 : T ≤ 12) : 1 / 6 ≤ 2 / T ∧ 2 / T ≤ 1 / 4 := by
  have hT : (0 : ℝ) < T := by linarith
  constructor
  · rw [le_div_iff₀ hT]; linarith
  · rw [div_le_iff₀ hT]; linarith

/-- Microbarom peak frequency in Hz (our bar around "near 0.2 Hz"). -/
axiom f_mb : ℝ
axiom microbarom_measured : (0.15 : ℝ) < f_mb ∧ f_mb < 0.25

/-- The frequency-doubled swell band `[1/6, 1/4]` Hz overlaps the measured bar, and the
prediction for a 10 s swell, 0.2 Hz, lies inside it. -/
theorem microbarom_within_error_bar : 0.15 < (2 : ℝ) / 10 ∧ (2 : ℝ) / 10 < 0.25 ∧
    |f_mb - 2 / 10| < 0.05 := by
  have m := microbarom_measured
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> linarith [m.1, m.2]

end

end WikiPhysics.Infrasound
