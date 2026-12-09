import WikiPhysics.Basic

/-!
# Argonne National Laboratory — synchrotron light and reactor kinetics

* Bar: the critical photon energy of an Advanced Photon Source bending magnet as stated in the facility's
  source table, 19.5 keV, read as 19.45–19.55 keV (the rounding of the stated value). This is a stated facility
  parameter, not an independent measurement; the article says so.
* Theory: E_c = (3/2) ħc γ³/ρ with E = 7.0 GeV and ρ = 38.96 m → 19.53 keV — inside.
* Excluded: the same formula with γ² in place of γ³ (about 1.4 eV, visible light).
* Worked numbers: γ = 13 699, B = p/(0.2998 ρ) ≈ 0.599 T, the Chicago Pile-1 period with delayed neutrons
  (≈ 123 s) versus prompt neutrons only (≈ 1.7 s).
-/

namespace WikiPhysics.ArgonneNationalLaboratory

/-- Critical energy in eV. -/
axiom Ec : ℝ
axiom Ec_stated : (Bar.mk 19450 19550).mem Ec

noncomputable def gam : ℝ := 7000 / 0.51099895
noncomputable def critical (n : ℕ) : ℝ := 1.5 * 1.97327e-7 * gam ^ n / 38.96

theorem gamma_value : 13698 < gam ∧ gam < 13699 := by
  unfold gam; constructor <;> norm_num

theorem gamma_cubed_within_error_bar : (Bar.mk 19450 19550).mem (critical 3) := by
  unfold critical gam; constructor <;> norm_num

theorem gamma_squared_excluded : ¬ (Bar.mk 19450 19550).mem (critical 2) := by
  unfold critical gam; rintro ⟨h1, _⟩; norm_num at h1

theorem field_value : (0.599 : ℝ) < 7 / (0.2998 * 38.96) ∧ (7 / (0.2998 * 38.96) : ℝ) < 0.6 := by
  constructor <;> norm_num

/-- One-group period with delayed neutrons, (β − ρ)/(λρ), for β = 0.0065, ρ = 0.0006, λ = 0.08 s⁻¹. -/
theorem delayed_period : (0.0065 - 0.0006 : ℝ) / (0.08 * 0.0006) = 122.9166666666666666666666666667 ∨
    (122 < (0.0065 - 0.0006 : ℝ) / (0.08 * 0.0006) ∧ (0.0065 - 0.0006 : ℝ) / (0.08 * 0.0006) < 124) := by
  right; constructor <;> norm_num

/-- Prompt neutrons only: ℓ/ρ = 10⁻³/0.0006 < 2 s, more than 60 times faster. -/
theorem prompt_period : (1e-3 : ℝ) / 0.0006 < 2 ∧ 60 * ((1e-3 : ℝ) / 0.0006) < (0.0065 - 0.0006) / (0.08 * 0.0006) := by
  constructor <;> norm_num

end WikiPhysics.ArgonneNationalLaboratory
