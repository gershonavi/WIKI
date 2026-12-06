import WikiPhysics.Basic

/-!
# Recrystallization (chemistry) — worked numbers

Benzoic acid from water: 4.75 g of product (plus 0.25 g of a soluble impurity)
dissolved in 90 mL of boiling water and cooled in ice.
Solubilities of benzoic acid in water: 56.31 g/L at 100 °C, 1.7 g/L at 0 °C,
3.44 g/L at 25 °C.
-/

namespace WikiPhysics.Recrystallization

/-- Minimum volume of boiling water: 4.75 g / 56.31 g/L is between 84.3 and 84.4 mL. -/
theorem min_volume : (0.0843 : ℝ) < 4.75 / 56.31 ∧ 4.75 / 56.31 < (0.0844 : ℝ) := by
  constructor <;> norm_num

/-- Loss to the cold mother liquor and recovery, cooling to 0 °C. -/
theorem recovery_ice : (0.090 : ℝ) * 1.7 = 0.153 ∧ (4.75 : ℝ) - 0.153 = 4.597 ∧
    (0.967 : ℝ) < 4.597 / 4.75 ∧ 4.597 / 4.75 < (0.968 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Cooling only to room temperature (25 °C) loses twice as much. -/
theorem recovery_room : (0.090 : ℝ) * 3.44 = 0.3096 ∧
    (0.934 : ℝ) < (4.75 - 0.3096) / 4.75 ∧ (4.75 - 0.3096) / 4.75 < (0.935 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- The impurity stays in solution if its cold solubility exceeds 0.25 g / 0.090 L ≈ 2.78 g/L. -/
theorem impurity_threshold : (2.77 : ℝ) < 0.25 / 0.090 ∧ 0.25 / 0.090 < (2.78 : ℝ) := by
  constructor <;> norm_num

/-- Two successive recrystallizations at 96.8 % each keep 93.7 %. -/
theorem two_passes : (0.937 : ℝ) < 0.968 * 0.968 ∧ (0.968 : ℝ) * 0.968 < 0.938 := by
  constructor <;> norm_num

/-- Freezing-point depression from 5 mol % impurity:
ΔT = R Tm² x / ΔH_fus with Tm = 395.5 K, ΔH_fus = 18.0 kJ/mol. -/
theorem mp_depression :
    (3.61 : ℝ) < 8.314 * 395.5 ^ 2 * 0.05 / 18000 ∧ 8.314 * 395.5 ^ 2 * 0.05 / 18000 < (3.62 : ℝ) := by
  constructor <;> norm_num

/-- Measured solubility of benzoic acid in water at 0 °C (g/L). -/
axiom S0 : ℝ
axiom S0_measured : (pm 1.7 0.1).mem S0

/-- Every solubility inside the error bar gives a recovery of 4.597 ± 0.009 g. -/
theorem recovery_within_error_bar (s : ℝ) (hs : (pm 1.7 0.1).mem s) :
    (pm 4.597 0.009).mem (4.75 - 0.090 * s) := by
  obtain ⟨h1, h2⟩ := hs
  change (1.7 : ℝ) - 0.1 ≤ s at h1
  change s ≤ (1.7 : ℝ) + 0.1 at h2
  constructor
  · show (4.597 : ℝ) - 0.009 ≤ 4.75 - 0.090 * s; linarith
  · show (4.75 : ℝ) - 0.090 * s ≤ 4.597 + 0.009; linarith

/-- The naive "everything comes back" (4.75 g) is excluded by the measured solubility. -/
theorem full_recovery_excluded : ¬ (pm 4.597 0.009).mem 4.75 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Measured melting point of pure benzoic acid (K). -/
axiom Tm : ℝ
axiom Tm_measured : (pm 395.5 0.2).mem Tm

/-- A sample with 5 mol % impurity (predicted to melt ≈ 3.6 K lower) is distinguishable
from the pure compound: its melting point lies outside the error bar. -/
theorem impure_mp_excluded : ¬ (pm 395.5 0.2).mem (395.5 - 3.61) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.Recrystallization
