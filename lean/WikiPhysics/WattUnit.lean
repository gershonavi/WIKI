import Mathlib

/-!
# Watt — ואט

* `kettle`: 230 V · 10 A = 2300 W, R = 23 Ω, and heating 1 kg of water by 80 K takes between 145 and 146 s.
* `kilowatt_hour`: 1 kWh = 3.6·10⁶ J; `standby`: 10 W for a year is 87.6 kWh.
* `line_loss`: I = P/V gives I²R = P²R/V²; `line_examples`: 0.3125 MW at 400 kV and 5 MW at 100 kV;
  `voltage_square`: k times the voltage divides the loss by k².
* `metric_horsepower`: 75·9.80665 is between 735.49 and 735.50 W.
* `person`: 2000 kcal per day is between 96 and 97 W. `pulse`: 10 PW · 20 fs = 200 J.
* `earth_sunlight`: 1361·π·(6.371·10⁶)² is between 1.73·10¹⁷ and 1.74·10¹⁷ W.
No experimental axiom: solar irradiance, radius and heat capacity are entered as rounded tabulated values.
-/

namespace WikiPhysics.WattUnit

noncomputable section

theorem kettle : (230 : ℝ) * 10 = 2300 ∧ (230 : ℝ) / 10 = 23 ∧ (230 : ℝ) ^ 2 / 23 = 2300 ∧
    (145 : ℝ) < 4186 * 80 / 2300 ∧ 4186 * 80 / 2300 < (146 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem kilowatt_hour : (1000 : ℝ) * 3600 = 3.6e6 := by norm_num

theorem standby : (10 : ℝ) * (365 * 24) / 1000 = 87.6 := by norm_num

theorem line_loss (P V R : ℝ) : (P / V) ^ 2 * R = P ^ 2 * R / V ^ 2 := by
  rw [div_pow]; ring

theorem line_examples : ((1e8 : ℝ) / 400000) ^ 2 * 5 = 312500 ∧ ((1e8 : ℝ) / 100000) ^ 2 * 5 = 5000000 := by
  constructor <;> norm_num

theorem voltage_square (P V R k : ℝ) : P ^ 2 * R / (k * V) ^ 2 = P ^ 2 * R / V ^ 2 / k ^ 2 := by
  rw [div_div, mul_pow, mul_comm (k ^ 2)]

theorem metric_horsepower : (735.49 : ℝ) < 75 * 9.80665 ∧ 75 * 9.80665 < (735.50 : ℝ) := by
  constructor <;> norm_num

theorem person : (96 : ℝ) < 2000 * 4184 / 86400 ∧ 2000 * 4184 / 86400 < (97 : ℝ) := by
  constructor <;> norm_num

theorem pulse : (1e16 : ℝ) * 2e-14 = 200 := by norm_num

theorem earth_sunlight : 1.73e17 < 1361 * Real.pi * 6371000 ^ 2 ∧ 1361 * Real.pi * 6371000 ^ 2 < 1.74e17 := by
  have a : (3.1415 : ℝ) < Real.pi := by have := Real.pi_gt_d4; linarith
  have b : Real.pi < 3.1416 := Real.pi_lt_d4
  constructor <;> nlinarith

end

end WikiPhysics.WattUnit
