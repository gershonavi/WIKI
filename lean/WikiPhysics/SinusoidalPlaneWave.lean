import WikiPhysics.Basic

/-!
# Sinusoidal plane wave — worked numbers

* wavelength, spatial frequency, temporal frequency and angular wave number for green light
  (λ = 500 nm), FM radio (100 MHz) and the note A (440 Hz in air);
* an oblique wave n = (0.6, 0.8): unit length and the crest spacing / apparent speed along x;
* sine and cosine forms differ by a phase π/2; circular polarization has constant |E|;
* field amplitudes of sunlight (1361 W/m²): E₀ = √(2 I Z₀) ≈ 1013 V/m, B₀ = E₀/c ≈ 3.38 μT;
* Maxwell's plane-wave speed 1/√(μ₀ε₀) against Michelson's 1926 measurement of c.
-/

namespace WikiPhysics.SinusoidalPlaneWave

open Real

/-- Green light, λ = 500 nm: spatial frequency ν = 1/λ = 2 × 10⁶ cycles per metre. -/
theorem green_nu : (1 : ℝ) / 500e-9 = 2e6 := by norm_num

/-- Temporal frequency f = c/λ ∈ (5.995, 5.996) × 10¹⁴ Hz. -/
theorem green_f : (5.995e14 : ℝ) < 299792458 / 500e-9 ∧ (299792458 : ℝ) / 500e-9 < 5.996e14 := by
  constructor <;> norm_num

/-- Angular wave number k = 2π/λ ∈ (1.2566, 1.2567) × 10⁷ rad/m. -/
theorem green_k : (1.2566e7 : ℝ) < 2 * π / 500e-9 ∧ 2 * π / 500e-9 < (1.2567e7 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- FM radio at 100 MHz: λ = c/f ∈ (2.99, 3.00) m. -/
theorem fm_wavelength : (2.99 : ℝ) < 299792458 / 100e6 ∧ (299792458 : ℝ) / 100e6 < 3.00 := by
  constructor <;> norm_num

/-- The note A (440 Hz) in air at 343 m/s: λ ∈ (0.779, 0.780) m. -/
theorem sound_wavelength : (0.779 : ℝ) < 343 / 440 ∧ (343 : ℝ) / 440 < 0.780 := by
  constructor <;> norm_num

/-- The propagation direction n = (0.6, 0.8) is a unit vector. -/
theorem n_unit : (0.6 : ℝ) ^ 2 + 0.8 ^ 2 = 1 := by norm_num

/-- Along the x axis the crests of that wave (λ = 1 m) are λ/0.6 ∈ (1.66, 1.67) m apart, and
they seem to move at c/0.6 > c (a phase pattern, not a signal). -/
theorem trace_spacing : (1.66 : ℝ) < 1 / 0.6 ∧ (1 : ℝ) / 0.6 < 1.67 ∧
    (299792458 : ℝ) < 299792458 / 0.6 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Sine form vs cosine form: sin(a + π/2) = cos a, so φ' = φ + π/2. -/
theorem sine_cosine_shift (a : ℝ) : sin (a + π / 2) = cos a := Real.sin_add_pi_div_two a

/-- Circular polarization E = A(cos θ, sin θ): |E|² = A² for every θ. -/
theorem circular_constant (A θ : ℝ) : (A * cos θ) ^ 2 + (A * sin θ) ^ 2 = A ^ 2 := by
  have := Real.cos_sq_add_sin_sq θ
  linear_combination A ^ 2 * this

/-- Sunlight, I = 1361 W/m², Z₀ = 376.730 Ω: E₀ = √(2 I Z₀) ∈ (1012.6, 1012.7) V/m. -/
theorem sun_E0 : (1012.6 : ℝ) < Real.sqrt (2 * 1361 * 376.730) ∧
    Real.sqrt (2 * 1361 * 376.730) < (1012.7 : ℝ) := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- … and B₀ = E₀/c ∈ (3.377, 3.379) μT. -/
theorem sun_B0 : (3.377e-6 : ℝ) < 1012.6 / 299792458 ∧ (1012.7 : ℝ) / 299792458 < 3.379e-6 := by
  constructor <;> norm_num

/-! ## Maxwell's plane wave vs Michelson -/

/-- The speed of a plane-wave solution of Maxwell's equations in vacuum, 1/√(μ₀ε₀), in km/s
(equal to the SI value of c). -/
def cPlaneWave : ℝ := 299792.458

/-- Michelson (Mount Wilson, 1926): c = 299 796 ± 4 km/s. -/
axiom cMichelson : ℝ
axiom cMichelson_measured : (pm 299796 4).mem cMichelson

theorem maxwell_within_error_bar : (pm 299796 4).mem cPlaneWave := by
  unfold cPlaneWave; constructor <;> norm_num

/-- Forgetting the refractive index of air (n = 1.000293) would give c/n ≈ 299 704.6 km/s,
which the measurement (reduced to vacuum) excludes. -/
theorem in_air_excluded : ¬ (pm 299796 4).mem (299792.458 / 1.000293) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.SinusoidalPlaneWave
