import WikiPhysics.Basic

/-!
# Polarization of waves (קיטוב (גלים))

* **Exact algebra.**
  - `ellipse_equation`: if `Ex = a cos τ` and `Ey = b cos(τ + φ)` then
    `(Ex/a)² + (Ey/b)² − 2 (Ex/a)(Ey/b) cos φ = sin² φ` (the polarization ellipse);
  - `stokes_identity`: `(a² − b²)² + (2ab cos φ)² + (2ab sin φ)² = (a² + b²)²`, i.e. a fully
    polarized wave lies on the Poincaré sphere, `S₁² + S₂² + S₃² = S₀²`;
  - `brewster_rp_zero`, `brewster_snell`, `brewster_rs`: with `cos θᵢ = 1/√(1+n²)`,
    `cos θₜ = n/√(1+n²)` (i.e. `tan θ_B = n`) Snell's law holds, the p-amplitude numerator
    `n cos θᵢ − cos θₜ` vanishes, and `r_s = (1 − n²)/(1 + n²)`; for `n = 3/2`, `r_s = −5/13`;
  - `malus_three_polarizers`: `½ · cos²(π/4) · cos²(π/4) = 1/8`;
  - `rayleigh_60`: `sin²/(1 + cos²)` at 60° equals `3/5`;
  - `ellipse_axes`: `A² = (5+√13)/2`, `B² = (5−√13)/2` satisfy `A² + B² = 5`, `A²B² = 3`.
* **Numbers.** Normal-incidence glass reflectance `(0.5/2.5)² = 0.04`; zero-order quartz
  quarter-wave plate `589 nm / (4 · 0.0091) ∈ (16.18, 16.19) μm`; sucrose rotation
  `66.5 · 2 · 0.1 = 13.3°`; Faraday-isolator length `(π/4)/134 ∈ (5.86, 5.87) mm`; spin angular
  momentum per energy `λ/(2πc) ∈ (5.64, 5.66) × 10⁻¹⁶ s` at 1064 nm; intensity of a 1 V/m
  amplitude wave `1/(2 · 376.73) ∈ (0.001327, 0.001328) W/m²`; degree of polarization `1/4`
  of the mixture `(4, 1, 0, 0)`.
* **Measured value (axiom; the bar is ours).** The refractive index of water at 589 nm and
  20 °C, commonly quoted as 1.333, is the axiom `n_water ∈ 1.3330 ± 0.0002` (our bar).
  `water_reflectance_prediction` derives from it the normal-incidence reflectance
  `((n−1)/(n+1))² ∈ (0.0203, 0.0205)`. This is a prediction; no measured reflectance of
  water is compared here, so there is no `*_within_error_bar` theorem.
* **Not checked.** The Fresnel equations themselves (derived from Maxwell boundary
  conditions in the article), the Jones-matrix products, the value 0.7805 of
  `cos²(9°)^10`, the material constants (Δn of quartz, the Verdet constant of TGG, the
  specific rotation of sucrose), which are quoted approximately from memory.
-/

namespace WikiPhysics.WavePolarization
open WikiPhysics Real

noncomputable section

theorem ellipse_equation (a b τ φ : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a * cos τ) / a) ^ 2 + ((b * cos (τ + φ)) / b) ^ 2
      - 2 * ((a * cos τ) / a) * ((b * cos (τ + φ)) / b) * cos φ = sin φ ^ 2 := by
  have h1 : (a * cos τ) / a = cos τ := by field_simp
  have h2 : (b * cos (τ + φ)) / b = cos (τ + φ) := by field_simp
  rw [h1, h2, cos_add]
  have e1 := sin_sq_add_cos_sq τ
  have e2 := sin_sq_add_cos_sq φ
  linear_combination (sin φ ^ 2) * e1 - (cos τ ^ 2) * e2

theorem stokes_identity (a b φ : ℝ) :
    (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b * cos φ) ^ 2 + (2 * a * b * sin φ) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by
  have e := sin_sq_add_cos_sq φ
  linear_combination (4 * a ^ 2 * b ^ 2) * e

/-- Example of the article: `a = 2`, `b = 1`, `φ = 60°`: `S = (5, 3, 2, 2√3)`. -/
theorem stokes_example : (3 : ℝ) ^ 2 + 2 ^ 2 + (2 * sqrt 3) ^ 2 = 5 ^ 2 := by
  have : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  linear_combination 4 * this

theorem ellipse_axes :
    (5 + sqrt 13) / 2 + (5 - sqrt 13) / 2 = (5 : ℝ) ∧
    ((5 + sqrt 13) / 2) * ((5 - sqrt 13) / 2) = (3 : ℝ) := by
  have : sqrt 13 ^ 2 = 13 := sq_sqrt (by norm_num)
  constructor
  · ring
  · linear_combination (-1/4 : ℝ) * this

/-- Brewster geometry: `cos θᵢ = 1/s`, `sin θᵢ = n/s`, `cos θₜ = n/s`, `sin θₜ = 1/s`,
with `s = √(1 + n²)`. -/
def s (n : ℝ) : ℝ := sqrt (1 + n ^ 2)

lemma s_pos (n : ℝ) : 0 < s n := sqrt_pos.mpr (by positivity)
lemma s_sq (n : ℝ) : s n ^ 2 = 1 + n ^ 2 := sq_sqrt (by positivity)

theorem brewster_unit (n : ℝ) : (n / s n) ^ 2 + (1 / s n) ^ 2 = 1 := by
  have h := s_sq n
  have h2 : (1 + n ^ 2) ≠ 0 := by positivity
  rw [div_pow, div_pow, h]
  first | (field_simp; ring) | field_simp

/-- Snell's law `1 · sin θᵢ = n sin θₜ` holds for the Brewster pair. -/
theorem brewster_snell (n : ℝ) : n / s n = n * (1 / s n) := by ring

/-- The numerator of `r_p`, `n cos θᵢ − cos θₜ`, vanishes. -/
theorem brewster_rp_zero (n : ℝ) : n * (1 / s n) - n / s n = 0 := by ring

/-- `r_s = (cos θᵢ − n cos θₜ)/(cos θᵢ + n cos θₜ) = (1 − n²)/(1 + n²)` at Brewster. -/
theorem brewster_rs (n : ℝ) :
    (1 / s n - n * (n / s n)) / (1 / s n + n * (n / s n)) = (1 - n ^ 2) / (1 + n ^ 2) := by
  have hp := (s_pos n).ne'
  have h2 : (1 + n ^ 2) ≠ 0 := by positivity
  have e1 : 1 / s n - n * (n / s n) = (1 - n ^ 2) / s n := by ring
  have e2 : 1 / s n + n * (n / s n) = (1 + n ^ 2) / s n := by ring
  rw [e1, e2]
  first | (field_simp; ring) | field_simp

theorem brewster_rs_glass : (1 - (3/2 : ℝ) ^ 2) / (1 + (3/2) ^ 2) = -5 / 13 := by norm_num

theorem malus_three_polarizers : (1/2 : ℝ) * cos (π/4) ^ 2 * cos (π/4) ^ 2 = 1/8 := by
  rw [cos_pi_div_four]
  have h2 : (sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  rw [h2]; norm_num

theorem rayleigh_60 : sin (π/3) ^ 2 / (1 + cos (π/3) ^ 2) = 3/5 := by
  rw [sin_pi_div_three, cos_pi_div_three]
  have h3 : (sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  rw [h3]; norm_num

theorem glass_normal : ((1.5 - 1) / (1.5 + 1) : ℝ) ^ 2 = 0.04 := by norm_num

theorem quarter_wave_quartz :
    (16.18e-6 : ℝ) < 589e-9 / (4 * 0.0091) ∧ 589e-9 / (4 * 0.0091) < (16.19e-6 : ℝ) := by
  constructor <;> norm_num

theorem sucrose : (66.5 : ℝ) * 2 * 0.1 = 13.3 := by norm_num

theorem isolator_length : (5.86e-3 : ℝ) < (π / 4) / 134 ∧ (π / 4) / 134 < 5.87e-3 := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have e : (π / 4) / 134 = π / 536 := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem spin_per_energy :
    (5.64e-16 : ℝ) < 1064e-9 / (2 * π * c) ∧ 1064e-9 / (2 * π * c) < 5.66e-16 := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have hc : c = 299792458 := rfl
  rw [hc]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

theorem unit_amplitude_intensity :
    (0.001327 : ℝ) < 1 / (2 * 376.73) ∧ 1 / (2 * 376.73) < (0.001328 : ℝ) := by
  constructor <;> norm_num

theorem dop_mixture : sqrt ((1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) / 4 = 1 / 4 := by simp

/-! ## Refractive index of water (our bar) -/

/-- Refractive index of water at 589 nm, 20 °C. -/
axiom n_water : ℝ
/-- `1.3330 ± 0.0002` (our bar around the commonly quoted 1.333). -/
axiom n_water_bar : (pm 1.3330 0.0002).mem n_water

theorem water_reflectance_prediction :
    0.0203 < ((n_water - 1) / (n_water + 1)) ^ 2 ∧ ((n_water - 1) / (n_water + 1)) ^ 2 < 0.0205 := by
  obtain ⟨h1, h2⟩ := n_water_bar
  simp only [pm] at h1 h2
  have hp : 0 < n_water + 1 := by linarith
  have lo : (0.1426 : ℝ) < (n_water - 1) / (n_water + 1) := by
    rw [lt_div_iff₀ hp]; linarith
  have hi : (n_water - 1) / (n_water + 1) < (0.1431 : ℝ) := by
    rw [div_lt_iff₀ hp]; linarith
  constructor <;> nlinarith

end

end WikiPhysics.WavePolarization
