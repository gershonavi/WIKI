import WikiPhysics.Basic

/-!
# Outline of applied physics — the iodine-stabilised helium–neon laser (metrology, laser physics)

* Experimental axiom: the frequency of the He–Ne laser at 633 nm stabilised on the a₁₆ (or f)
  component of the R(127) 11–5 line of ¹²⁷I₂, as recommended by the CIPM (mise en pratique of the
  metre): f = 473 612 353 604 kHz with relative standard uncertainty 2.1 × 10⁻¹¹, i.e. ±10 kHz.
* Vacuum wavelength λ = c/f: between 632.991 212 55 and 632.991 212 61 nm for every f in the bar.
* Excluded: 632.8 nm, the nominal He–Ne wavelength usually quoted; it is (approximately) the
  wavelength in *air*, a different quantity: with n_air ∈ (1.000276, 1.000278) the air wavelength
  lies between 632.8152 and 632.8167 nm.
-/

namespace WikiPhysics.OutlineOfAppliedPhysics

/-- Laser frequency in kHz. -/
axiom fHeNe : ℝ
axiom cipm : (pm 473612353604 10).mem fHeNe

/-- Vacuum wavelength in nm: c = 2.99792458 × 10¹⁴ nm·kHz. -/
noncomputable def lambdaVac : ℝ := 2.99792458e14 / fHeNe

theorem vacuum_wavelength_window : (632.99121255 : ℝ) < lambdaVac ∧ lambdaVac < 632.99121261 := by
  obtain ⟨h1, h2⟩ := cipm
  change (473612353604 : ℝ) - 10 ≤ fHeNe at h1
  change fHeNe ≤ (473612353604 : ℝ) + 10 at h2
  have hf : 0 < fHeNe := by linarith
  unfold lambdaVac
  constructor
  · rw [lt_div_iff₀ hf]; nlinarith
  · rw [div_lt_iff₀ hf]; nlinarith

theorem nominal_632_8_excluded : lambdaVac ≠ 632.8 := by
  have := vacuum_wavelength_window.1; intro h; rw [h] at this; norm_num at this

/-- Air wavelength λ/n for a refractive index of air between 1.000276 and 1.000278. -/
theorem air_wavelength_window (n : ℝ) (hn1 : 1.000276 < n) (hn2 : n < 1.000278) :
    632.8152 < lambdaVac / n ∧ lambdaVac / n < 632.8167 := by
  obtain ⟨l1, l2⟩ := vacuum_wavelength_window
  have hn : 0 < n := by linarith
  constructor
  · rw [lt_div_iff₀ hn]; nlinarith
  · rw [div_lt_iff₀ hn]; nlinarith

end WikiPhysics.OutlineOfAppliedPhysics
