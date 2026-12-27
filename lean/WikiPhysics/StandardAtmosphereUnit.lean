import Mathlib

/-!
# Standard atmosphere (unit) — אטמוספירה (יחידת מידה)

`atm` = 101325 Pa is a definition.

* `mercury_column`: 13595.1·9.80665·0.760 is within 0.02 Pa of 101325.
* `mercury_within_error_bar`: with the measured density of mercury at 0 °C as an axiom (13595.1 ± 0.1 kg/m³; OUR bar), a
  column of 0.760 m gives one atmosphere to within 1 Pa.
* `water_column`: between 10.33 and 10.34 m.
* `torr`: 101325/760 = 20265/152, between 133.322 and 133.323 Pa.
* `psi`, `technical`, `tyre`, `blood_pressure`, `table_force`, `magdeburg`, `scale_height`: the remaining numbers.
-/

namespace WikiPhysics.StandardAtmosphereUnit

noncomputable section

def atm : ℝ := 101325
def gn : ℝ := 9.80665

theorem mercury_column : |13595.1 * gn * 0.760 - atm| < 0.02 := by
  unfold gn atm
  rw [abs_lt]; constructor <;> norm_num

axiom rhoHg : ℝ
axiom rhoHg_bar : |rhoHg - 13595.1| ≤ 0.1

theorem mercury_within_error_bar : |rhoHg * gn * 0.760 - atm| ≤ 1 := by
  have h := abs_le.mp rhoHg_bar
  unfold gn atm
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem water_column : (10.33 : ℝ) < atm / (1000 * gn) ∧ atm / (1000 * gn) < 10.34 := by
  unfold gn atm; constructor <;> norm_num

theorem torr : atm / 760 = 20265 / 152 ∧ (133.322 : ℝ) < atm / 760 ∧ atm / 760 < 133.323 := by
  unfold atm; refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem psi : (14.695 : ℝ) < atm / 6894.757 ∧ atm / 6894.757 < 14.697 := by
  unfold atm; constructor <;> norm_num

theorem technical : (1.033 : ℝ) < atm / (gn * 1e4) ∧ atm / (gn * 1e4) < 1.034 := by
  unfold atm gn; constructor <;> norm_num

theorem tyre : (3.17 : ℝ) < 32 / 14.696 + 1 ∧ (32 : ℝ) / 14.696 + 1 < 3.18 := by
  constructor <;> norm_num

theorem blood_pressure :
    (0.157 : ℝ) < 120 / 760 ∧ (120 : ℝ) / 760 < 0.158 ∧ (15990 : ℝ) < 120 / 760 * atm ∧ 120 / 760 * atm < 16000 := by
  unfold atm; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem table_force : atm * (0.8 * 0.6) = 48636 := by unfold atm; norm_num

theorem magdeburg : (19890 : ℝ) < atm * (Real.pi * 0.25 ^ 2) ∧ atm * (Real.pi * 0.25 ^ 2) < 19900 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold atm
  constructor <;> nlinarith

theorem scale_height :
    (8400 : ℝ) < 8.314 * 288 / (0.02896 * 9.807) ∧ (8.314 : ℝ) * 288 / (0.02896 * 9.807) < 8450 := by
  constructor <;> norm_num

end

end WikiPhysics.StandardAtmosphereUnit
