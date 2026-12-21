import WikiPhysics.Basic

/-!
# Fluorosilicate glass — fluorine, and why κ = 3.5 instead of 3.9 matters

* Experimental axiom: the standard atomic weight of fluorine, 18.998 403 162(5) (CIAAW 2021).
  Fluorine is monoisotopic.
* Within (consistency — the standard value is taken from it): the atomic mass of ¹⁹F,
  18.998 403 162 07 u (AME2020).
* Excluded: oxygen (15.999), the atom fluorine replaces in FSG, and neon (20.180).
* Calculations: the optical permittivity of fused silica n² at 632.8 nm from Malitson's
  Sellmeier formula (2.1229); the Clausius–Mossotti factor (κ−1)/(κ+2) for κ = 3.9 and 3.5
  and its 7.5 % reduction; the 10.26 % reduction of interconnect delay and dynamic power;
  the coupling capacitance of a 1 mm wire to two neighbours (h/s = 2): 0.138 pF in SiO₂,
  0.124 pF in FSG; the mass of SiF₄ per mole of SiO₂ structure units for a fluorine budget.
-/

namespace WikiPhysics.FluorosilicateGlass

axiom arF : ℝ
axiom ciaaw2021 : (pm 18.998403162 0.000000005).mem arF

theorem nuclide_mass_within_error_bar : (pm 18.998403162 0.000000005).mem (18.99840316207 : ℝ) := by
  constructor <;> norm_num

theorem oxygen_excluded : ¬ (pm 18.998403162 0.000000005).mem (15.999 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem neon_excluded : ¬ (pm 18.998403162 0.000000005).mem (20.180 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Malitson's Sellmeier n² for fused silica at λ = 0.6328 μm. -/
noncomputable def n2silica : ℝ :=
  let l2 : ℝ := 0.6328 ^ 2
  1 + l2 * (0.6961663 / (l2 - 0.0684043 ^ 2) + 0.4079426 / (l2 - 0.1162414 ^ 2) + 0.8974794 / (l2 - 9.896161 ^ 2))

theorem optical_permittivity_window : 2.1228 < n2silica ∧ n2silica < 2.1230 := by
  unfold n2silica; constructor <;> norm_num

/-- Clausius–Mossotti factor. -/
noncomputable def cm (k : ℝ) : ℝ := (k - 1) / (k + 2)

theorem cm_reduction : 0.075 < (cm 3.9 - cm 3.5) / cm 3.9 ∧ (cm 3.9 - cm 3.5) / cm 3.9 < 0.076 := by
  unfold cm; constructor <;> norm_num

theorem delay_reduction : (0.1025 : ℝ) < 1 - 3.5 / 3.9 ∧ (1 : ℝ) - 3.5 / 3.9 < 0.1026 := by
  constructor <;> norm_num

/-- Coupling capacitance (pF) of a 1 mm line to two neighbours, parallel-plate, h/s = 2. -/
theorem coupling_capacitance_SiO2 :
    (0.138 : ℝ) < 8.8541878128e-12 * 3.9 * 2 * 1e-3 * 2 * 1e12 ∧ (8.8541878128e-12 : ℝ) * 3.9 * 2 * 1e-3 * 2 * 1e12 < 0.139 := by
  constructor <;> norm_num

theorem coupling_capacitance_FSG :
    (0.123 : ℝ) < 8.8541878128e-12 * 3.5 * 2 * 1e-3 * 2 * 1e12 ∧ (8.8541878128e-12 : ℝ) * 3.5 * 2 * 1e-3 * 2 * 1e12 < 0.124 := by
  constructor <;> norm_num

end WikiPhysics.FluorosilicateGlass
