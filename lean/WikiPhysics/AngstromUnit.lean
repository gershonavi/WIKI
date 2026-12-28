import WikiPhysics.Basic

/-!
# Angstrom — אנגסטרום

* `size_of_atom`: the energy ħ²/(2 m r²) − K/r has zero slope at r = ħ²/(m K).
* `photon_energy`: h c/e = 12398 eV·Å; `sodium`, `cadmium_line`: 10¹⁰/1553163.5 = 6438.47.
* `copper_cell`: (3.61 Å)³ against 4 M/(ρ N_A); `mean_free_path`: 660 Å.

**Experimental axiom**: 1 Å* = 1.00001495(90)e−10 m (CODATA 2018, table of x-ray values, published standard uncertainty).
`angstrom_star_outside_error_bar`: 1 Å itself lies outside the bar: the x-ray unit differs from the angstrom by at least 14 parts per million.
`bearden_estimate_refuted`: so the difference is larger than the 5 ppm that Bearden estimated in 1965 (that figure is from the literature, not an axiom).

**Not checked:** history, table of sizes, unit status.
-/

namespace WikiPhysics.AngstromUnit

noncomputable section

theorem size_of_atom (H m K : ℝ) (hH : 0 < H) (hm : 0 < m) (hK : 0 < K) :
    -(H ^ 2) / (m * (H ^ 2 / (m * K)) ^ 3) + K / (H ^ 2 / (m * K)) ^ 2 = 0 := by
  have a := hH.ne'
  have b := hm.ne'
  have d := hK.ne'
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; simp)

theorem photon_energy : (12398 : ℝ) < h * c / e * 1e10 ∧ h * c / e * 1e10 < (12398.5 : ℝ) := by
  unfold h c e; constructor <;> norm_num

theorem cadmium_line : (6438.47 : ℝ) < 1e10 / 1553163.5 ∧ (1e10 / 1553163.5 : ℝ) < 6438.48 := by
  constructor <;> norm_num

theorem copper_cell : (3.61 : ℝ) ^ 3 < 4 * (63.55 / 8.96) / NA * 1e24 ∧ 4 * (63.55 / 8.96) / NA * 1e24 < (3.62 : ℝ) ^ 3 := by
  unfold NA; constructor <;> norm_num

theorem electron_wavelength : |(12.26 : ℝ) ^ 2 / 150 - 1| < 0.003 := by
  rw [abs_lt]; constructor <;> norm_num

theorem bragg : (0.273 : ℝ) < 1.541 / 5.64 ∧ (1.541 / 5.64 : ℝ) < 0.274 := by constructor <;> norm_num

axiom angstrom_star : ℝ
/-- m; published standard uncertainty -/
axiom angstrom_star_bar : (pm 1.00001495e-10 0.00000090e-10).mem angstrom_star

theorem angstrom_star_outside_error_bar : ¬ (pm 1.00001495e-10 0.00000090e-10).mem 1e-10 := by
  intro ⟨a, _⟩
  norm_num at a

theorem bearden_estimate_refuted : (1e-10 : ℝ) * (1 + 14e-6) < angstrom_star := by
  obtain ⟨a, _⟩ := angstrom_star_bar
  exact lt_of_lt_of_le (by norm_num) a

end

end WikiPhysics.AngstromUnit
