import WikiPhysics.Basic

/-!
# Vacuum permeability — μ₀ after the 2019 SI, through the fine-structure constant

* Experimental axiom: fine-structure constant, CODATA 2022: α = 7.2973525643(11) × 10⁻³
  (from atom-recoil and electron g − 2 measurements).
* Theory: the pre-2019 SI fixed μ₀ = 4π × 10⁻⁷ H/m. With e, h, c exact, μ₀ = 2αh/(e²c), so the old
  definition corresponds to α_old = 4π × 10⁻⁷ e² c/(2h) = 7.29735256(54) × 10⁻³… — inside the bar:
  the new SI is continuous with the old one (π bounded to 20 digits).
* Excluded: Eddington's α = 1/137 (μ₀ off by 2.6 × 10⁻⁴) and an unrationalized μ₀ = 10⁻⁷ H/m.
* Worked numbers: force between parallel wires for the old ampere; CODATA 2018 vs 2022 shifts of μ₀.
-/

namespace WikiPhysics.VacuumPermeability

/-- CODATA 2022: α = 7.2973525643(11) × 10⁻³. -/
axiom alpha : ℝ
axiom alpha_measured : (pm 7.2973525643e-3 0.0000000011e-3).mem alpha

/-- α implied by the old exact μ₀ = 4π × 10⁻⁷: α = μ₀ e² c/(2h). -/
noncomputable def alpha_old : ℝ := 4 * Real.pi * 1e-7 * e ^ 2 * c / (2 * h)

theorem old_SI_within_error_bar : (pm 7.2973525643e-3 0.0000000011e-3).mem alpha_old := by
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  unfold alpha_old e c h
  constructor
  · change (7.2973525643e-3 : ℝ) - 0.0000000011e-3 ≤ _
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  · change _ ≤ (7.2973525643e-3 : ℝ) + 0.0000000011e-3
    rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem eddington_excluded : ¬ (pm 7.2973525643e-3 0.0000000011e-3).mem (1 / 137) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Unrationalized μ₀ = 10⁻⁷ would imply α = 10⁻⁷ e² c/(2h), about 5.8 × 10⁻⁴. -/
theorem unrationalized_excluded : ¬ (pm 7.2973525643e-3 0.0000000011e-3).mem (1e-7 * e ^ 2 * c / (2 * h)) := by
  unfold e c h; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Old ampere: F/L = μ₀ I²/(2π r) with μ₀ = 4π × 10⁻⁷, I = 1 A, r = 1 m. -/
theorem old_ampere (hp : Real.pi ≠ 0) : 4 * Real.pi * 1e-7 * 1 ^ 2 / (2 * Real.pi * 1) = (2e-7 : ℝ) := by
  field_simp; norm_num

/-- c² = 1/(μ₀ε₀): with μ₀ = 4π × 10⁻⁷, ε₀ = 1/(μ₀c²). -/
theorem c_squared (μ ε : ℝ) (hμ : μ ≠ 0) (hε : ε = 1 / (μ * c ^ 2)) : 1 / (μ * ε) = c ^ 2 := by
  have hc : c ≠ 0 := by unfold c; norm_num
  rw [hε]; field_simp

theorem codata_shifts : (1.25663706212 : ℝ) / 1.25663706144 - 1 < 5.5e-10 ∧
    (1.25663706127 : ℝ) / 1.25663706144 - 1 < 0 := by
  constructor <;> norm_num

end WikiPhysics.VacuumPermeability
