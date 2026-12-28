import Mathlib

/-!
# Relativistic quantum chemistry — כימיה קוונטית יחסותית

* `gold_speed`: 79/137.036 lies between 0.576 and 0.577.
* `gold_contraction`: √(1 − (79/137.036)²) lies between 0.817 and 0.818, a contraction of 18 per cent.
* `expansion_check`: 1 − x/2 − x²/8 squared differs from 1 − x by x³/8 + x⁴/64.
* `uranium_dirac`: the Dirac 1s binding for Z = 92 lies between 132.2 and 132.4 keV.
* `uranium_bohr`: the Bohr value lies between 115.1 and 115.2 keV.
* `dirac_within_error_bar`: Dirac value minus the measured Lamb shift gives 131.7 to 132.0 keV.
* `bohr_excluded`: the Bohr value lies more than 16 keV below the measured binding energy.
* `gold_wavelength`, `silver_wavelength`: 1239.84/2.4 and 1239.84/3.9 nm.

Experimental axiom: ground-state Lamb shift of hydrogen-like uranium 460.2 ± 4.6 eV (Gumberidze et al.,
PRL 2005, published bar, quoted from memory); the binding energy is the Dirac value minus it.
Interband energies and battery voltages are rounded literature values, not derived here.
-/

namespace WikiPhysics.RelativisticQuantumChemistry

noncomputable section

open Real

theorem gold_speed : (0.576 : ℝ) < 79 / 137.036 ∧ 79 / 137.036 < (0.577 : ℝ) := by
  constructor <;> norm_num

theorem gold_contraction : (0.817 : ℝ) < √(1 - (79 / 137.036) ^ 2) ∧
    √(1 - (79 / 137.036) ^ 2) < (0.818 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem expansion_check (x : ℝ) :
    (1 - x / 2 - x ^ 2 / 8) ^ 2 - (1 - x) = x ^ 3 / 8 + x ^ 4 / 64 := by ring

/-- Dirac 1s binding energy in keV for a point nucleus -/
def dirac (Z : ℝ) : ℝ := 510.99895 * (1 - √(1 - (Z / 137.036) ^ 2))

/-- Bohr binding energy in keV -/
def bohr (Z : ℝ) : ℝ := 510.99895 / 2 * (Z / 137.036) ^ 2

theorem root_uranium : (0.7411 : ℝ) < √(1 - (92 / 137.036) ^ 2) ∧
    √(1 - (92 / 137.036) ^ 2) < (0.7412 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem uranium_dirac : (132.2 : ℝ) < dirac 92 ∧ dirac 92 < (132.4 : ℝ) := by
  obtain ⟨a, b⟩ := root_uranium
  unfold dirac
  constructor <;> linarith

theorem uranium_bohr : (115.1 : ℝ) < bohr 92 ∧ bohr 92 < (115.2 : ℝ) := by
  unfold bohr; constructor <;> norm_num

axiom lamb : ℝ
/-- Lamb shift of U⁹¹⁺ in keV: 0.4602 ± 0.0046 -/
axiom lamb_bar : |lamb - 0.4602| ≤ 0.0046

/-- measured binding energy in keV -/
def measured : ℝ := dirac 92 - lamb

theorem dirac_within_error_bar : (131.7 : ℝ) < measured ∧ measured < (132.0 : ℝ) := by
  obtain ⟨a, b⟩ := uranium_dirac
  have c := abs_le.mp lamb_bar
  unfold measured
  constructor <;> linarith [c.1, c.2]

theorem bohr_excluded : bohr 92 + 16 < measured := by
  linarith [uranium_bohr.2, dirac_within_error_bar.1]

/-- the pure Dirac value is itself excluded: a non-zero Lamb shift is measured -/
theorem lamb_shift_positive : 0 < lamb := by
  have c := (abs_le.mp lamb_bar).1
  linarith

theorem gold_wavelength : (516 : ℝ) < 1239.84 / 2.4 ∧ 1239.84 / 2.4 < (517 : ℝ) := by
  constructor <;> norm_num

theorem silver_wavelength : (317 : ℝ) < 1239.84 / 3.9 ∧ 1239.84 / 3.9 < (318 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.RelativisticQuantumChemistry
