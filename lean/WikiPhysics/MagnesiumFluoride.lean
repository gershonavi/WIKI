import WikiPhysics.Basic

/-!
# Magnesium fluoride (מגנזיום פלואוריד)

Exact statements:
* `equal_amplitudes`: the two reflections cancel exactly when `n_c² = n`;
* `quarter_wave`: `(n - n_c²)²/(n + n_c²)²` is 1.26 % for 1.52 and 1.38, against 4.26 % for bare glass;
* `waveplate`, `lyman`, `solubility`: worked numbers.

Experiment (axiom):
* `rho`: density 3.148 g/cm³ (handbook value), with a bar of 1 % (**ours**).
* `xray_density_within_error_bar`: two formula units in the tetragonal cell 4.621 × 4.621 × 3.052 Å give a density in the bar.
The cell, the indices and the band gap are handbook values from memory.
-/

namespace WikiPhysics.MagnesiumFluoride

noncomputable section

theorem equal_amplitudes (n c : ℝ) (h1 : c + 1 ≠ 0) (h2 : n + c ≠ 0) :
    (c - 1) / (c + 1) = (n - c) / (n + c) ↔ c ^ 2 = n := by
  rw [div_eq_div_iff h1 h2]
  constructor <;> intro h <;> nlinarith

theorem bare : (0.0425 : ℝ) < ((1.52 - 1) / (1.52 + 1)) ^ 2 ∧ (((1.52 - 1) / (1.52 + 1)) ^ 2 : ℝ) < (0.0426 : ℝ) := by
  norm_num

theorem quarter_wave : (0.0125 : ℝ) < ((1.52 - 1.38 ^ 2) / (1.52 + 1.38 ^ 2)) ^ 2 ∧
    (((1.52 - 1.38 ^ 2) / (1.52 + 1.38 ^ 2)) ^ 2 : ℝ) < (0.0127 : ℝ) := by norm_num

/-- 14 surfaces: 54 % without the coating, 84 % with it -/
theorem camera : ((1 : ℝ) - 0.0426) ^ 14 < 0.55 ∧ (0.83 : ℝ) < (1 - 0.0126) ^ 14 := by norm_num

theorem thickness : (99 : ℝ) < 550 / (4 * 1.38) ∧ (550 / (4 * 1.38) : ℝ) < (100 : ℝ) := by norm_num

theorem waveplate : (12400 : ℝ) < 589 / (4 * 0.0118) ∧ (589 / (4 * 0.0118) : ℝ) < (12500 : ℝ) := by norm_num

/-- energy of a 121.567 nm photon, eV: above the 8.5 eV gap of quartz, below the 11 eV gap of MgF₂ -/
theorem lyman : (8.5 : ℝ) < 1239.84 / 121.567 ∧ (1239.84 / 121.567 : ℝ) < (10.8 : ℝ) := by norm_num

/-- `4 s³ = Ksp` has its root between 2.3e-4 and 2.4e-4 mol/L; 0.13 g/L is about nine times more -/
theorem solubility : 4 * (2.3e-4 : ℝ) ^ 3 < 5.16e-11 ∧ (5.16e-11 : ℝ) < 4 * (2.4e-4) ^ 3 ∧
    (8.5 : ℝ) < 0.13 / (62.302 * 2.4e-4) ∧ (0.13 / (62.302 * 2.3e-4) : ℝ) < 9.1 := by norm_num

/-! ## Density -/

axiom rho : ℝ
axiom rho_bar : (pm 3.148 0.0315).mem rho

/-- g/cm³, cell in Å -/
def rho_x : ℝ := 2 * 62.302 / 6.02214076e23 / (4.621 ^ 2 * 3.052 * 1e-24)

theorem xray_density_within_error_bar : (pm 3.148 0.0315).mem rho_x := by
  unfold rho_x
  constructor <;> norm_num [pm]

end

end WikiPhysics.MagnesiumFluoride
