import WikiPhysics.Basic

/-!
# Ultrasound (על-קול)

Checks of the derivations and worked examples of the article.

* **Speed of sound in air**: `c = √(γRT/M)` with `γ = 1.4`, `R = k_B N_A` (exact), `T = 293.15 K`,
  `M = 0.0289647 kg/mol` lies in `(343.0, 343.5) m/s`; wavelength at 20 kHz in `(1.71, 1.72) cm`.
* **Reflection at an interface**: from continuity of pressure `pᵢ + p_r = p_t` and of particle
  velocity `Z₂(pᵢ - p_r) = Z₁ p_t` follows `p_r/pᵢ = (Z₂-Z₁)/(Z₂+Z₁)`; energy conservation
  `R + T = 1` with `T = 4Z₁Z₂/(Z₁+Z₂)²`. Numerical `R` for tissue/air, tissue/bone, fat/muscle
  (impedances are rounded textbook values, inputs).
* **Pulse-echo, attenuation, Doppler, intensity, near field, transducer thickness, mechanical
  index, pulse rate, bat echo**: the arithmetic of each worked example.
* **Doppler**: the exact two-way factor `(c+u)/(c-u) - 1` differs from `2u/c` by `2u²/(c(c-u))`.
* **Minnaert resonance**: `k/m = 12πγp₀R/(4πρR³) = 3γp₀/(ρR²)`, and for `R = 1 mm` in water the
  frequency `√(3γp₀/ρ)/(2πR)` lies in `(3.2, 3.3) kHz`.

**Experimental axiom**: the speed of sound in dry air at 20 °C, `343.2 m/s`, with a bar of
`± 0.3 m/s` that is *ours* (value quoted from memory). `c_air_within_error_bar` proves that the
ideal-gas Newton–Laplace formula falls inside this bar.
-/

namespace WikiPhysics.Ultrasound

open WikiPhysics

noncomputable section

/-! ## Speed of sound and wavelength -/

def cAirSq : ℝ := 1.4 * R * 293.15 / 0.0289647
def cAir : ℝ := Real.sqrt cAirSq

theorem cAirSq_bounds : (343.0 : ℝ) ^ 2 < cAirSq ∧ cAirSq < (343.5 : ℝ) ^ 2 := by
  unfold cAirSq R kB NA; constructor <;> norm_num

theorem cAir_bounds : 343.0 < cAir ∧ cAir < 343.5 := by
  obtain ⟨a, b⟩ := cAirSq_bounds
  unfold cAir
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr a
  · exact (Real.sqrt_lt' (by norm_num)).mpr b

/-- Measured speed of sound in dry air at 20 °C (m/s). -/
axiom c_air : ℝ
/-- `343.2 ± 0.3 m/s`; the bar is ours (value from memory). -/
axiom c_air_bar : 342.9 ≤ c_air ∧ c_air ≤ 343.5

theorem c_air_within_error_bar : 342.9 ≤ cAir ∧ cAir ≤ 343.5 := by
  obtain ⟨a, b⟩ := cAir_bounds
  constructor <;> linarith

theorem wavelength_20kHz : 0.0171 < cAir / 20000 ∧ cAir / 20000 < 0.0172 := by
  obtain ⟨a, b⟩ := cAir_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem wavelengths : (343 : ℝ) / 40000 = 0.008575 ∧ (1480 : ℝ) / 1e6 = 0.00148 ∧
    (1540 : ℝ) / 5e6 = 0.000308 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## Reflection at an interface -/

theorem reflection_amplitude (Z₁ Z₂ pi pr pt : ℝ) (h₁ : 0 < Z₁) (h₂ : 0 < Z₂) (hpi : pi ≠ 0)
    (hp : pi + pr = pt) (hv : Z₂ * (pi - pr) = Z₁ * pt) :
    pr / pi = (Z₂ - Z₁) / (Z₂ + Z₁) := by
  have hs : Z₂ + Z₁ ≠ 0 := by positivity
  subst hp
  have hpr : pr * (Z₂ + Z₁) = pi * (Z₂ - Z₁) := by linear_combination (-1 : ℝ) * hv
  rw [div_eq_div_iff hpi hs]
  linear_combination hpr

theorem energy_conservation (Z₁ Z₂ : ℝ) (h₁ : 0 < Z₁) (h₂ : 0 < Z₂) :
    ((Z₂ - Z₁) / (Z₂ + Z₁)) ^ 2 + 4 * Z₁ * Z₂ / (Z₁ + Z₂) ^ 2 = 1 := by
  have hs : Z₂ + Z₁ ≠ 0 := by positivity
  have hs' : Z₁ + Z₂ ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp | ring

def Rrefl (Z₁ Z₂ : ℝ) : ℝ := ((Z₂ - Z₁) / (Z₂ + Z₁)) ^ 2

theorem R_tissue_air : 0.998 < Rrefl 1.63 0.000413 := by unfold Rrefl; norm_num
theorem R_tissue_bone : 0.42 < Rrefl 1.63 7.8 ∧ Rrefl 1.63 7.8 < 0.43 := by
  unfold Rrefl; constructor <;> norm_num
theorem R_fat_muscle : 0.010 < Rrefl 1.38 1.70 ∧ Rrefl 1.38 1.70 < 0.011 := by
  unfold Rrefl; constructor <;> norm_num

/-! ## Pulse-echo ranging and attenuation -/

theorem echo_tissue : (1540 : ℝ) * 65e-6 / 2 = 0.05005 := by norm_num
theorem echo_parking : 0.99 < (343 : ℝ) * 5.83e-3 / 2 ∧ (343 : ℝ) * 5.83e-3 / 2 < 1.01 := by
  constructor <;> norm_num
theorem round_trip_15cm : 1.94e-4 < 2 * (0.15 : ℝ) / 1540 ∧ 2 * (0.15 : ℝ) / 1540 < 1.95e-4 := by
  constructor <;> norm_num
theorem frame_rate : 40 < (1 / 1.95e-4 : ℝ) / 128 ∧ (1 / 1.95e-4 : ℝ) / 128 < 40.1 := by
  constructor <;> norm_num
theorem attenuation_5MHz : (0.5 : ℝ) * 5 * 20 = 50 ∧ (0.5 : ℝ) * 15 * 20 = 150 := by
  constructor <;> norm_num
/-- 50 dB is a factor `10⁵` in intensity. -/
theorem dB50 : (10 : ℝ) ^ 5 = 1e5 := by norm_num
theorem axial_resolution : 2 * (0.31 : ℝ) = 0.62 ∧ (0.62 : ℝ) / 2 = 0.31 := by
  constructor <;> norm_num

/-! ## Near field and divergence (D = 10 mm, λ = 0.308 mm) -/

theorem near_field : 81 < (10 : ℝ) ^ 2 / (4 * 0.308) ∧ (10 : ℝ) ^ 2 / (4 * 0.308) < 81.3 := by
  constructor <;> norm_num
theorem divergence : 0.037 < 1.22 * (0.308 : ℝ) / 10 ∧ 1.22 * (0.308 : ℝ) / 10 < 0.038 := by
  constructor <;> norm_num

/-! ## Doppler -/

theorem doppler_example : 1620 < 2 * (5e6 : ℝ) * 0.5 * 0.5 / 1540 ∧
    2 * (5e6 : ℝ) * 0.5 * 0.5 / 1540 < 1625 := by
  constructor <;> norm_num

/-- Exact two-way factor minus the first-order formula. -/
theorem doppler_first_order (c u : ℝ) (hc : 0 < c) (hu : u < c) :
    (c + u) / (c - u) - 1 - 2 * u / c = 2 * u ^ 2 / (c * (c - u)) := by
  have h1 : c - u ≠ 0 := by intro h; linarith
  have h2 : c ≠ 0 := ne_of_gt hc
  first | (field_simp; ring) | field_simp | ring

/-! ## Intensity and pressure -/

theorem pressure_1Wcm2 : 1.7e5 < Real.sqrt (2 * 1.48e6 * 1e4) ∧ Real.sqrt (2 * 1.48e6 * 1e4) < 1.73e5 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem mechanical_index : (2 : ℝ) / Real.sqrt 4 = 1 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

theorem pzt_thickness : (4000 : ℝ) / (2 * 5e6) = 4e-4 := by norm_num

/-! ## Minnaert resonance -/

theorem minnaert_omega_sq (γ p ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R) :
    12 * Real.pi * γ * p * R / (4 * Real.pi * ρ * R ^ 3) = 3 * γ * p / (ρ * R ^ 2) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : ρ ≠ 0 := ne_of_gt hρ
  have h2 : R ≠ 0 := ne_of_gt hR
  first | (field_simp; ring) | field_simp | ring

def minnaertSpeed : ℝ := Real.sqrt (3 * 1.4 * 101325 / 998)

theorem minnaertSpeed_bounds : 20.6 < minnaertSpeed ∧ minnaertSpeed < 20.7 := by
  unfold minnaertSpeed
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

def f0_1mm : ℝ := minnaertSpeed / (2 * Real.pi * 1e-3)

theorem f0_1mm_bounds : 3200 < f0_1mm ∧ f0_1mm < 3300 := by
  obtain ⟨a, b⟩ := minnaertSpeed_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold f0_1mm
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## Bat echolocation -/

theorem bat : (343 : ℝ) / 50000 = 0.00686 ∧ 0.0174 < 2 * (3 : ℝ) / 343 ∧ 2 * (3 : ℝ) / 343 < 0.0176 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.Ultrasound
