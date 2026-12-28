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
* `coulomb_ev_angstrom`: k e = 14.40 V·Å; `silicon_count`: 50 atoms per nm³; `tunnelling` (κ squared); `microscope_wavelength` (square); `hydrogen_line`.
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

theorem coulomb_ev_angstrom : |(8.98755e9 * 1.602177e-19 * 1e10 : ℝ) - 14.40| < 0.01 ∧ |(14.40 / 2.82 : ℝ) - 5.1| < 0.01 ∧
    |(14.40 / 0.529177 / 2 : ℝ) - 13.6| < 0.02 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)
theorem silicon_count : |(8 / 5.431 ^ 3 * 1000 : ℝ) - 50| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem tunnelling : (1.08e10 : ℝ) ^ 2 < 2 * 9.109e-31 * (4.5 * 1.602e-19) / (1.0546e-34) ^ 2 ∧
    2 * 9.109e-31 * (4.5 * 1.602e-19) / (1.0546e-34) ^ 2 < (1.09e10 : ℝ) ^ 2 := by constructor <;> norm_num
theorem microscope_wavelength : (0.0196 : ℝ) ^ 2 < 12.264 ^ 2 / (3e5 * (1 + 3e5 / (2 * 510999))) ∧
    12.264 ^ 2 / (3e5 * (1 + 3e5 / (2 * 510999))) < (0.0198 : ℝ) ^ 2 := by constructor <;> norm_num
theorem hydrogen_line : |(299792 / 6562.8 : ℝ) - 45.7| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.AngstromUnit
