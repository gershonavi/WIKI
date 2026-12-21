import WikiPhysics.Basic

/-!
# Annealing (glass) — viscosity of a borosilicate glass and the annealing and strain points

* Experimental axiom: NIST SRM 717a (high-boron glass), certified viscosity
  log₁₀[η / (Pa·s)] = 1.00 ± 0.06 at 1555 °C (95 % simultaneous confidence interval).
* Within (consistency: the certified fit itself): the consensus Fulcher equation
  log₁₀η = −2.5602 + 4852.2/(t − 192.462) gives 1.0009 at 1555 °C.
* Excluded: extrapolating the non-certified low-temperature (beam-bending/parallel-plate) fit
  log₁₀η = −3.012 + 5495.3/(t − 148.1) up to 1555 °C gives 0.894 — outside the bar, so each fit
  must be used only in its own temperature range.
* Calculations: annealing point (η = 10¹² Pa·s = 10¹³ P) from the low-temperature fit between 514 and
  515 °C; strain point (η = 10^13.5 Pa·s) between 480 and 482 °C; Maxwell relaxation time η/G with
  G = 30 GPa: 33 s at the annealing point. Thermal stress E α ΔT/(1 − ν) for soda-lime glass
  (E = 70 GPa, α = 9 × 10⁻⁶ /K, ν = 0.22, ΔT = 50 K) between 40 and 41 MPa.
-/

namespace WikiPhysics.AnnealingGlass

axiom logEta1555 : ℝ
axiom srm717a : (pm 1.00 0.06).mem logEta1555

noncomputable def fulcherCertified (t : ℝ) : ℝ := -2.5602 + 4852.2 / (t - 192.462)
noncomputable def fulcherLowT (t : ℝ) : ℝ := -3.012 + 5495.3 / (t - 148.1)

theorem certified_fit_within_error_bar : (pm 1.00 0.06).mem (fulcherCertified 1555) := by
  unfold fulcherCertified; constructor <;> norm_num

theorem lowT_extrapolation_excluded : ¬ (pm 1.00 0.06).mem (fulcherLowT 1555) := by
  unfold fulcherLowT; rintro ⟨h, _⟩; norm_num at h

/-- Temperature at which the low-temperature fit reaches log₁₀η = L. -/
noncomputable def tAt (L : ℝ) : ℝ := 148.1 + 5495.3 / (L + 3.012)

theorem annealing_point_window : 514 < tAt 12 ∧ tAt 12 < 515 := by
  unfold tAt; constructor <;> norm_num

theorem strain_point_window : 480 < tAt 13.5 ∧ tAt 13.5 < 482 := by
  unfold tAt; constructor <;> norm_num

theorem maxwell_time_annealing : (1e12 : ℝ) / 30e9 < 34 ∧ 33 < (1e12 : ℝ) / 30e9 := by
  constructor <;> norm_num

noncomputable def thermalStressMPa : ℝ := 70e3 * 9e-6 * 50 / (1 - 0.22)

theorem thermal_stress_window : 40 < thermalStressMPa ∧ thermalStressMPa < 41 := by
  unfold thermalStressMPa; constructor <;> norm_num

end WikiPhysics.AnnealingGlass
