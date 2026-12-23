import WikiPhysics.Basic

/-!
# Acoustic holography — wavelength, sampling and the evanescent cut-off under water

* Experimental axiom: speed of sound in pure water at 20 °C, c = 1482.36 ± 0.015 m/s
  (Del Grosso & Mader 1972).
* Within: at 5 kHz the wavelength λ = c/f lies in [0.296469, 0.296475] m, so a hydrophone array
  sampled at λ/2 needs spacing ≤ 0.148 m; a surface pattern with period 5 cm has
  (κ/2π)² = 1/0.05² − (f/c)² between 388.62 and 388.63 m⁻² — positive, so it radiates only
  evanescent waves that decay away from the surface. Both propagate the bar.
* Excluded: using the speed of sound in air (343 m/s), which would give λ = 0.0686 m.
* Calculations: the angular-spectrum propagator e^{i k_z Δz} with k_z² = k² − k_x² − k_y² has
  modulus 1 for propagating waves and e^{−κΔz} for evanescent ones (stated as the algebraic
  identity k_z² = −κ² when k_x² + k_y² = k² + κ²).
-/

namespace WikiPhysics.AcousticHolography

axiom cWater : ℝ
axiom delGrossoMader : (pm 1482.36 0.015).mem cWater

theorem wavelength_within_error_bar (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    0.296469 ≤ c / 5000 ∧ c / 5000 ≤ 0.296475 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

theorem half_wavelength_spacing (c : ℝ) (hc : (pm 1482.36 0.015).mem c) : c / 5000 / 2 ≤ 0.1483 := by
  have := (wavelength_within_error_bar c hc).2; linarith

theorem air_excluded : ¬ (0.296469 ≤ (343 : ℝ) / 5000) := by norm_num

theorem evanescent_within_error_bar (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    388.62 ≤ 400 - (5000 / c) ^ 2 ∧ 400 - (5000 / c) ^ 2 ≤ 388.63 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc
  have hpos : 0 < c := by linarith
  have u1 : 3.37296 ≤ 5000 / c := by rw [le_div_iff₀ hpos]; nlinarith
  have u2 : 5000 / c ≤ 3.37304 := by rw [div_le_iff₀ hpos]; nlinarith
  constructor <;> nlinarith

theorem evanescent_kz (k kx ky κ : ℝ) (h : kx ^ 2 + ky ^ 2 = k ^ 2 + κ ^ 2) :
    k ^ 2 - kx ^ 2 - ky ^ 2 = -κ ^ 2 := by linarith

end WikiPhysics.AcousticHolography
