import WikiPhysics.Basic

/-!
# Electronvolt — אלקטרון וולט

* Uses the exact SI constants and the shared axiom `m_e_bar` (CODATA 2022, published bar) of WikiPhysics.Basic.
* `hc_value`: hc between 1239.84 and 1239.85 eV nm. `temperature`: 11604.5 K. `frequency`, `molar`: 1 eV in Hz and per mole.
* `electron_within_error_bar`: m_e c² lies between 510.99 and 511.00 keV for every m_e inside the published bar.
* `helium`, `pion_range`, `fission_ratio`, `cosmic_ray`, `beam`, `speed`: worked numbers.
-/

namespace WikiPhysics.ElectronvoltUnit

noncomputable section

theorem hc_value : (1239.84 : ℝ) < h * c / e * 1e9 ∧ h * c / e * 1e9 < (1239.85 : ℝ) := by
  unfold h c e; constructor <;> norm_num

theorem temperature : (11604.5 : ℝ) < e / kB ∧ e / kB < (11604.6 : ℝ) := by
  unfold e kB; constructor <;> norm_num

theorem frequency : (2.4179e14 : ℝ) < e / h ∧ e / h < (2.418e14 : ℝ) := by
  unfold e h; constructor <;> norm_num

theorem molar : (96485 : ℝ) < e * NA ∧ e * NA < (96486 : ℝ) := by
  unfold e NA; constructor <;> norm_num

theorem electron_within_error_bar : (510990 : ℝ) < m_e * c ^ 2 / e ∧ m_e * c ^ 2 / e < (511000 : ℝ) := by
  obtain ⟨h1, h2⟩ := m_e_bar
  have he : (0 : ℝ) < e := by unfold e; norm_num
  constructor
  · rw [lt_div_iff₀ he]; unfold c e; norm_num at *; linarith
  · rw [div_lt_iff₀ he]; unfold c e; norm_num at *; linarith

theorem helium : (28.3 : ℝ) < 0.0304 * 931.494 ∧ 0.0304 * 931.494 < (28.4 : ℝ) := by constructor <;> norm_num

theorem pion_range : (1.4 : ℝ) < 197.327 / 140 ∧ 197.327 / 140 < (1.41 : ℝ) := by constructor <;> norm_num

theorem fission_ratio : (2.4e6 : ℝ) < (2e8 / 235) / (4.1 / 12) ∧ (2e8 / 235) / (4.1 / 12) < (2.5e6 : ℝ) := by
  constructor <;> norm_num

theorem cosmic_ray : (48 : ℝ) < 3e20 * e ∧ 3e20 * e < (48.1 : ℝ) := by unfold e; constructor <;> norm_num

theorem beam : (326e6 : ℝ) < 3e14 * 6.8e12 * e ∧ 3e14 * 6.8e12 * e < (327e6 : ℝ) := by
  unfold e; constructor <;> norm_num

theorem speed : (1.87e7 : ℝ) ^ 2 < 2 * 1000 * e / 9.10938e-31 ∧ 2 * 1000 * e / 9.10938e-31 < (1.88e7 : ℝ) ^ 2 := by
  unfold e; constructor <;> norm_num

theorem lhc_proton : (7240 : ℝ) < 6.8e12 / 938.272e6 ∧ 6.8e12 / 938.272e6 < (7250 : ℝ) ∧
    (2.8 : ℝ) < c / (2 * (6.8e12 / 938.272e6) ^ 2) ∧ c / (2 * (6.8e12 / 938.272e6) ^ 2) < (2.9 : ℝ) := by
  unfold c; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.ElectronvoltUnit
