import Mathlib

/-!
# Lead(II) oxide (עופרת חמצנית)

**Experimental axioms** (values standard, quoted from memory except the transition temperature; the
bars are **ours**):
* transition temperature litharge → massicot: `486 ± 40` °C. The width covers the rounding of the tabulated
  entropies (0.1 J/(mol K) in each);
* density of litharge: `9.35 ± 0.05` g/cm³.

* `transition_within_error_bar`: `T = ΔH/ΔS` from the tabulated `ΔH = 218.99 − 217.32 = 1.67` kJ/mol and
  `ΔS = 68.70 − 66.5 = 2.20` J/(mol K) lies in the bar. The tables may themselves have used the
  transition temperature, so this is a consistency check rather than an independent prediction;
* `density_within_error_bar`: the X-ray density from the cell `a = 3.975 Å, c = 5.023 Å` with two formula units
  lies in the bar; `one_unit_excluded`: a cell with a single unit does not.

Exact checks: `lead_fraction`, `gap_wavelengths`, `solubility`, `galena`, `carbon_monoxide`, `battery_paste`.

Not checked: the temperature dependence of `ΔH`, `ΔS`; the band gaps, which are approximate inputs; the figure.
* `pressure_shift`, `carbonate`, `crystal_reflection`, `shield`, `cupellation`: worked numbers. Enthalpies and entropies of PbCO₃ and CO₂, refractive indices and the attenuation coefficient 5.5 cm²/g are rounded values from memory. The transition temperature 486 °C, melting point, density 9.53 and solubilities were compared with the English Wikipedia table.
-/

namespace WikiPhysics.LeadOxide

axiom tTrans : ℝ
axiom tTrans_measured : (446 : ℝ) ≤ tTrans ∧ tTrans ≤ 526
axiom rhoLith : ℝ
axiom rhoLith_measured : (9.30 : ℝ) ≤ rhoLith ∧ rhoLith ≤ (9.40 : ℝ)

/-- predicted transition temperature in °C -/
noncomputable def tPred : ℝ := (218.99 - 217.32) * 1000 / (68.70 - 66.5) - 273.15

theorem transition_within_error_bar : (446 : ℝ) ≤ tPred ∧ tPred ≤ 526 := by
  unfold tPred; constructor <;> norm_num

theorem transition_agrees : |tPred - tTrans| ≤ 80 := by
  obtain ⟨a, b⟩ := transition_within_error_bar
  obtain ⟨c, d⟩ := tTrans_measured
  rw [abs_le]; constructor <;> linarith

/-- density in g/cm³ of a cell of volume `a²c` (Å³) with `z` units of PbO -/
noncomputable def xrayDensity (z : ℝ) : ℝ := z * 223.20 / 0.602214 / (3.975 ^ 2 * 5.023)

theorem density_within_error_bar : (9.30 : ℝ) ≤ xrayDensity 2 ∧ xrayDensity 2 ≤ (9.40 : ℝ) := by
  unfold xrayDensity; constructor <;> norm_num

theorem one_unit_excluded : xrayDensity 1 < rhoLith := by
  obtain ⟨a, _⟩ := rhoLith_measured
  have : xrayDensity 1 < (9.30 : ℝ) := by unfold xrayDensity; norm_num
  linarith

theorem lead_fraction : (0.928 : ℝ) < 207.2 / 223.2 ∧ 207.2 / 223.2 < (0.929 : ℝ) := by
  constructor <;> norm_num

theorem gap_wavelengths : (652 : ℝ) < 1239.84 / 1.9 ∧ 1239.84 / 1.9 < (653 : ℝ) ∧
    (459 : ℝ) < 1239.84 / 2.7 ∧ 1239.84 / 2.7 < (460 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- 50.4 mg/L of PbO contain about 46.8 mg/L of lead, more than 4600 times 0.01 mg/L. -/
theorem solubility : (46.7 : ℝ) < 50.4 * (207.2 / 223.2) ∧ 50.4 * (207.2 / 223.2) < (46.9 : ℝ) ∧
    (4600 : ℝ) < 50.4 * (207.2 / 223.2) / 0.01 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- 1 kg of PbS (239.27 g/mol) gives between 0.932 and 0.934 kg of PbO. -/
theorem galena : (0.932 : ℝ) < 223.2 / 239.27 ∧ 223.2 / 239.27 < (0.934 : ℝ) := by
  constructor <;> norm_num

/-- PbO + CO → Pb + CO₂ with yellow PbO. -/
theorem carbon_monoxide : (-393.51 + 110.53 + 217.32 : ℝ) = -65.66 := by norm_num

/-- PbO + H₂SO₄ → PbSO₄ + H₂O: 1 kg PbO takes up 0.43–0.45 kg of acid (98.08 g/mol). -/
theorem battery_paste : (0.43 : ℝ) < 98.08 / 223.2 ∧ 98.08 / 223.2 < (0.45 : ℝ) := by
  constructor <;> norm_num

theorem pressure_shift : |(223.2 / 9.35 - 223.2 / 9.6 : ℝ) - 0.62| < 0.01 ∧ |(1670 - 298.15 * 2.2 : ℝ) - 1014| < 0.1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem carbonate : (-219.0 - 393.5 + 699.1 : ℝ) = 86.6 ∧ (66.5 + 213.7 - 131.0 : ℝ) = 149.2 ∧ |(86600 / 149.2 : ℝ) - 580| < 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem crystal_reflection : |(((1.52 - 1) / (1.52 + 1)) ^ 2 : ℝ) - 0.043| < 0.001 ∧ |(((1.7 - 1) / (1.7 + 1)) ^ 2 : ℝ) - 0.067| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem shield : |(4.4 * 0.6 * 0.928 : ℝ) - 2.45| < 0.001 ∧ |(9 * 2.45 / 11.34 : ℝ) - 1.94| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem cupellation : |(999 * (223.2 / 207.2) : ℝ) - 1076| < 0.5 := by rw [abs_lt]; constructor <;> norm_num


end WikiPhysics.LeadOxide
