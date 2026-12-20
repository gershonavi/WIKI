import WikiPhysics.Basic

/-!
# List of neutrino experiments — the total ⁸B solar neutrino flux measured by SNO

* Experimental axiom: the total flux of ⁸B solar neutrinos of all flavours, measured through
  the neutral-current reaction on deuterium, Φ = 5.25 ± 0.21 × 10⁶ cm⁻² s⁻¹ (SNO combined
  analysis, Aharmim et al., Phys. Rev. C 88, 025501, 2013: ±0.16 statistical, +0.11/−0.13
  systematic; the bar here adds the statistical and the larger systematic error in quadrature).
* Within: the standard solar model prediction (B16-GS98), 5.46 × 10⁶ — exactly at the upper
  edge of the bar; it lies well inside the model's own ±12 % theory uncertainty.
* Excluded: the hypothesis that solar neutrinos arrive as electron neutrinos only, in which
  case the total flux would equal the electron-neutrino flux seen in the charged-current
  channel, about 1.68 × 10⁶ (SNO 2005).
* Worked numbers: the inverse-beta-decay threshold, the Cherenkov threshold for electrons in
  water, and the baseline of the first oscillation maximum for reactor antineutrinos.
-/

namespace WikiPhysics.ListOfNeutrinoExperiments

/-- Total ⁸B neutrino flux in units of 10⁶ cm⁻² s⁻¹. -/
axiom phiB8 : ℝ
axiom sno_nc : (pm 5.25 0.21).mem phiB8

theorem ssm_within_error_bar : (pm 5.25 0.21).mem (5.46 : ℝ) := by
  constructor <;> norm_num

theorem electron_flavour_only_excluded : ¬ (pm 5.25 0.21).mem (1.68 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Only about a third of the ⁸B neutrinos arrive as νₑ: 1.68/Φ < 0.33. -/
theorem electron_fraction : 1.68 / phiB8 < 0.33 := by
  obtain ⟨h, _⟩ := sno_nc
  change (5.25 : ℝ) - 0.21 ≤ phiB8 at h
  have hp : 0 < phiB8 := by linarith
  rw [div_lt_iff₀ hp]; linarith

/-- Inverse beta decay ν̄ₑ + p → e⁺ + n: threshold ((m_n + m_e)² − m_p²)/(2 m_p), between 1.806
and 1.807 MeV. -/
theorem ibd_threshold :
    (1.806 : ℚ) < ((939.56542052 + 0.51099895) ^ 2 - 938.27208816 ^ 2) / (2 * 938.27208816) ∧
    ((939.56542052 + 0.51099895 : ℚ) ^ 2 - 938.27208816 ^ 2) / (2 * 938.27208816) < 1.807 := by
  constructor <;> norm_num

/-- Cherenkov threshold in water (n = 1.333): γ = 1/√(1 − 1/n²); γ² = n²/(n² − 1) lies between
2.28 and 2.29, so the electron needs a kinetic energy of about 0.26 MeV. -/
theorem cherenkov_gamma_sq : (2.28 : ℚ) < 1.333 ^ 2 / (1.333 ^ 2 - 1) ∧ (1.333 : ℚ) ^ 2 / (1.333 ^ 2 - 1) < 2.29 := by
  constructor <;> norm_num

/-- First oscillation maximum L = 1.2398 E/Δm² km (E in GeV, Δm² in eV²): reactor
antineutrinos of 4 MeV with Δm²₃₁ = 2.5 × 10⁻³ eV² peak at 1.98 km (Daya Bay's far hall). -/
theorem daya_bay_baseline : (1.2398 : ℚ) * 0.004 / 2.5e-3 = 1.98368 := by norm_num

end WikiPhysics.ListOfNeutrinoExperiments
