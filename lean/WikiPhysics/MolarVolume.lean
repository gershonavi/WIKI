import WikiPhysics.Basic

/-!
# Molar volume (נפח מולרי)

Exact constants: `R = k_B N_A` (SI 2019).

Experiment (two axioms, CODATA 2018 bars, silicon in vacuum at 22.5 °C):
* `a_Si`: lattice parameter 5.431020511(89) × 10⁻¹⁰ m;
* `V_Si`: molar volume 1.205883199(60) × 10⁻⁵ m³/mol.
* `silicon_within_error_bar`: `N_A a³/8` lies in the bar of the molar volume for **every** `a` in its bar.
  Since 2019 CODATA derives `V_Si` from `a` with exact `N_A`, so this is a consistency check of the published
  numbers, not an independent test of theory.

Other statements: the gas table, copper, glass of water, ethanol–water, vinegar and soda (worked numbers; the densities
used there are handbook values from memory).
-/

namespace WikiPhysics.MolarVolume

noncomputable section

open Real

/-- ideal-gas molar volume in L/mol -/
def Vid (T P : ℝ) : ℝ := 1000 * (R * T / P)

theorem gas_table :
    ((22.413 : ℝ) < Vid 273.15 101325 ∧ Vid 273.15 101325 < (22.415 : ℝ)) ∧
    ((22.710 : ℝ) < Vid 273.15 100000 ∧ Vid 273.15 100000 < (22.712 : ℝ)) ∧
    ((24.464 : ℝ) < Vid 298.15 101325 ∧ Vid 298.15 101325 < (24.466 : ℝ)) ∧
    ((24.789 : ℝ) < Vid 298.15 100000 ∧ Vid 298.15 100000 < (24.791 : ℝ)) := by
  unfold Vid R kB NA
  norm_num

/-! ## Silicon -/

axiom a_Si : ℝ
axiom a_Si_bar : (5.431020422e-10 : ℝ) ≤ a_Si ∧ a_Si ≤ (5.431020600e-10 : ℝ)

axiom V_Si : ℝ
axiom V_Si_bar : (1.205883139e-5 : ℝ) ≤ V_Si ∧ V_Si ≤ (1.205883259e-5 : ℝ)

theorem silicon_within_error_bar :
    (1.205883139e-5 : ℝ) ≤ NA * a_Si ^ 3 / 8 ∧ NA * a_Si ^ 3 / 8 ≤ (1.205883259e-5 : ℝ) := by
  obtain ⟨h1, h2⟩ := a_Si_bar
  have h0 : (0 : ℝ) ≤ a_Si := le_trans (by norm_num) h1
  have c1 : (5.431020422e-10 : ℝ) ^ 3 ≤ a_Si ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have c2 : a_Si ^ 3 ≤ (5.431020600e-10 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h2 3
  have n1 : (1.205883139e-5 : ℝ) ≤ NA * (5.431020422e-10 : ℝ) ^ 3 / 8 := by unfold NA; norm_num
  have n2 : NA * (5.431020600e-10 : ℝ) ^ 3 / 8 ≤ (1.205883259e-5 : ℝ) := by unfold NA; norm_num
  have hN : (0 : ℝ) < NA := by unfold NA; norm_num
  constructor
  · refine le_trans n1 ?_
    gcongr
  · refine le_trans ?_ n2
    gcongr

/-! ## Worked numbers -/

/-- copper, cm³/mol, and its density -/
theorem copper : (7.10 : ℝ) < NA * (3.615e-10) ^ 3 / 4 * 1e6 ∧ NA * (3.615e-10) ^ 3 / 4 * 1e6 < (7.12 : ℝ) ∧
    (8.93 : ℝ) < 63.55 / 7.11 ∧ (63.55 / 7.11 : ℝ) < (8.95 : ℝ) := by
  unfold NA
  norm_num

theorem fcc_count : (8 * (1 / 8) + 6 * (1 / 2) : ℝ) = 4 := by norm_num

/-- side of the cube per molecule: gas 3.3 nm, water 0.31 nm (cubes compared) -/
theorem spacing : (3.3e-9 : ℝ) ^ 3 < 22.4e-3 / NA ∧ 22.4e-3 / NA < (3.4e-9 : ℝ) ^ 3 ∧
    (3.1e-10 : ℝ) ^ 3 < 18.07e-6 / NA ∧ 18.07e-6 / NA < (3.2e-10 : ℝ) ^ 3 := by
  unfold NA
  norm_num

theorem mixing : (96.3 : ℝ) < (50 * 0.998 + 50 * 0.789) / 0.927 ∧
    ((50 * 0.998 + 50 * 0.789) / 0.927 : ℝ) < (96.5 : ℝ) := by norm_num

theorem soda : (2.9 : ℝ) < 10 / 84.0 * 24.465 ∧ (10 / 84.0 * 24.465 : ℝ) < (2.95 : ℝ) := by norm_num

theorem carbon_dioxide : (22.25 : ℝ) < 44.01 / 1.977 ∧ (44.01 / 1.977 : ℝ) < (22.27 : ℝ) := by norm_num

end

end WikiPhysics.MolarVolume
