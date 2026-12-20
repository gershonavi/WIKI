import WikiPhysics.Basic

/-!
# History of spectroscopy — from Balmer's formula to the hydrogen 1S–2S line

* Experimental axiom: the hydrogen 1S–2S transition frequency,
  2,466,061,413,187,035 ± 10 Hz (Parthey et al., Phys. Rev. Lett. 107, 203001, 2011).
  The ± 10 Hz is the stated measurement uncertainty.
* Bohr's model with the reduced mass of the electron, f = (3/4) R∞ c / (1 + mₑ/mₚ), lies
  within a *theory* window of ± 3 × 10¹⁰ Hz (about 1.2 × 10⁻⁵ relative) around the measurement.
  This window is the size of the corrections Bohr's model leaves out (Dirac fine structure and
  the Lamb shift, of relative order α²); it is not an experimental error bar.
* Excluded: Bohr with an infinitely heavy nucleus, even by the theory window; and the
  measurement's own ± 10 Hz bar excludes Bohr's model altogether.
* Worked numbers: Balmer's 1885 formula against Ångström's 1868 wavelengths, the Hα line from
  the Rydberg constant of hydrogen, the normal Zeeman splitting e/(4π mₑ), the resolving power
  needed for the sodium D doublet and a Raman-shifted line.
-/

namespace WikiPhysics.HistoryOfSpectroscopy

/-- The hydrogen 1S–2S frequency, in Hz. -/
axiom f1S2S : ℝ
axiom parthey_2011 : (pm 2466061413187035 10).mem f1S2S

/-- R∞ c in Hz (CODATA). -/
def rinfC : ℝ := 3289841960250800

/-- Bohr's 1S–2S frequency with an infinitely heavy nucleus. -/
noncomputable def bohrInf : ℝ := 3 / 4 * rinfC

/-- Bohr's 1S–2S frequency with the reduced mass (mₚ/mₑ = 1836.15267343). -/
noncomputable def bohrRed : ℝ := 3 / 4 * rinfC / (1 + 1 / 1836.15267343)

/-- Theory window ± 3 × 10¹⁰ Hz (see the module docstring: not an experimental bar). -/
def theoryWindow : Bar := pm 2466061413187035 3e10

theorem bohr_reduced_mass_within_error_bar : theoryWindow.mem bohrRed := by
  unfold theoryWindow bohrRed rinfC; constructor <;> norm_num

theorem bohr_infinite_mass_excluded : ¬ theoryWindow.mem bohrInf := by
  unfold theoryWindow bohrInf rinfC; rintro ⟨_, h⟩; norm_num at h

/-- The measurement's own ± 10 Hz bar excludes Bohr's model: QED is needed. -/
theorem bohr_excluded_by_measurement : ¬ (pm 2466061413187035 10).mem bohrRed := by
  unfold bohrRed rinfC; rintro ⟨h, _⟩; norm_num at h

/-- The measured frequency exceeds Bohr's reduced-mass value by more than 22.98 GHz. -/
theorem measured_exceeds_bohr : bohrRed + 22.98e9 < f1S2S := by
  obtain ⟨h, _⟩ := parthey_2011
  change (2466061413187035 : ℝ) - 10 ≤ f1S2S at h
  have : bohrRed < 2466038423686919 := by unfold bohrRed rinfC; norm_num
  linarith

/-- Balmer's formula, in nm, with B = 364.56 nm. -/
def balmer (n : ℚ) : ℚ := 364.56 * n ^ 2 / (n ^ 2 - 4)

theorem balmer_values :
    balmer 3 = 656.208 ∧ balmer 4 = 486.08 ∧ balmer 5 = 434 ∧ balmer 6 = 410.13 := by
  unfold balmer; norm_num

/-- Agreement with Ångström's 1868 wavelengths (656.210, 486.074, 434.010, 410.120 nm)
to within 0.01 nm (0.1 Å) for all four lines. -/
theorem balmer_matches_angstrom :
    |balmer 3 - 656.210| ≤ 0.01 ∧ |balmer 4 - 486.074| ≤ 0.01 ∧
    |balmer 5 - 434.010| ≤ 0.01 ∧ |balmer 6 - 410.120| ≤ 0.01 := by
  unfold balmer; norm_num [abs_le]

/-- Hα from the Rydberg constant of hydrogen, R_H = 109677.58 cm⁻¹: λ = 36/(5 R_H),
between 656.46 and 656.48 nm (vacuum). -/
theorem h_alpha_rydberg :
    (656.46 : ℝ) < 36 / (5 * 109677.58) * 1e7 ∧ 36 / (5 * 109677.58) * 1e7 < (656.48 : ℝ) := by
  constructor <;> norm_num

/-- The normal Zeeman splitting e/(4π mₑ) is between 13.99 and 14.00 GHz per tesla. -/
theorem zeeman_per_tesla :
    13.99e9 < 1.602176634e-19 / (4 * Real.pi * 9.1093837e-31) ∧
    1.602176634e-19 / (4 * Real.pi * 9.1093837e-31) < 14.00e9 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 4 * Real.pi * 9.1093837e-31 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Separating the sodium D lines (589.0 and 589.6 nm) needs a resolving power λ/Δλ above 980. -/
theorem sodium_resolving_power : (980 : ℚ) < 589.3 / 0.6 := by norm_num

/-- The 459 cm⁻¹ Raman line of CCl₄ excited at 514.5 nm appears between 526.9 and 527.0 nm. -/
theorem raman_ccl4 :
    (526.9 : ℝ) < 1e7 / (1e7 / 514.5 - 459) ∧ 1e7 / (1e7 / 514.5 - 459) < (527.0 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.HistoryOfSpectroscopy
