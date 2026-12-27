import Mathlib

/-!
# Dew point — נקודת הטל

* `magnus_inverse`: b·T/(c + T) = g gives T = c·g/(b − g).
* `example_25_60`: with ln 0.6 entered as −0.5108, g = 1.132 and T_d is between 16.6 and 16.8 °C.
* `steam_table_within_error_bar`: the Clausius–Clapeyron slope L/(R_v T²) at 293.15 K agrees with the logarithmic
  slope of the measured saturation pressure (axiom: 0.0620 per kelvin, OUR bar ±0.0010, read from steam tables around
  20 °C) within 0.0015 per kelvin.
* `cloud_base`: 1000/(9.8 − 1.8) = 125 m per degree.
* `windows`: the three glass temperatures; `rule_of_thumb`: 17 and 23.
* `vapour_density`, `air_conditioner`, `dew_yield`, `psychrometer`, `frost_point`: the added worked examples (logarithms entered as numbers).
-/

namespace WikiPhysics.DewPointBasics

noncomputable section

theorem magnus_inverse (b c g T : ℝ) (h1 : c + T ≠ 0) (h2 : b - g ≠ 0) (h : b * T / (c + T) = g) :
    T = c * g / (b - g) := by
  rw [div_eq_iff h1] at h
  rw [eq_div_iff h2]
  linarith

/-- g for 25 °C and 60 %, with ln 0.6 = −0.5108 -/
def g25 : ℝ := -0.5108 + 17.62 * 25 / (243.12 + 25)

theorem example_25_60 :
    (1.131 : ℝ) < g25 ∧ g25 < 1.133 ∧ (16.6 : ℝ) < 243.12 * g25 / (17.62 - g25) ∧
      243.12 * g25 / (17.62 - g25) < 16.8 := by
  unfold g25
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- d ln e_s / dT of water at 20 °C, 1/K -/
axiom logSlope : ℝ
axiom logSlope_bar : |logSlope - 0.0620| ≤ 0.0010

theorem steam_table_within_error_bar : |2.45e6 / (461.5 * 293.15 ^ 2) - logSlope| ≤ 0.0015 := by
  have h := abs_le.mp logSlope_bar
  have h1 : (0.0617 : ℝ) < 2.45e6 / (461.5 * 293.15 ^ 2) := by norm_num
  have h2 : (2.45e6 : ℝ) / (461.5 * 293.15 ^ 2) < 0.0619 := by norm_num
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem cloud_base : (1000 : ℝ) / (9.8 - 1.8) = 125 ∧ (1000 : ℝ) < 125 * (25 - 16.7) ∧ 125 * (25 - 16.7) < (1040 : ℝ) := by
  norm_num

theorem windows :
    (1.1 : ℝ) < 20 - 5.8 / 7.7 * 25 ∧ (20 : ℝ) - 5.8 / 7.7 * 25 < 1.2 ∧
      (10.9 : ℝ) < 20 - 2.8 / 7.7 * 25 ∧ (20 : ℝ) - 2.8 / 7.7 * 25 < 11.0 ∧
      (16.4 : ℝ) < 20 - 1.1 / 7.7 * 25 ∧ (20 : ℝ) - 1.1 / 7.7 * 25 < 16.5 := by norm_num

theorem rule_of_thumb : (25 : ℝ) - (100 - 60) / 5 = 17 ∧ (35 : ℝ) - (100 - 40) / 5 = 23 := by norm_num

theorem vapour_density : (0.0138 : ℝ) < 1900 / (461.5 * 298) ∧ (1900 : ℝ) / (461.5 * 298) < 0.0139 := by
  constructor <;> norm_num

theorem air_conditioner : (300 : ℝ) * 3.6 = 1080 ∧ (1.08 : ℝ) * 2.45e6 / 3600 = 735 := by constructor <;> norm_num

theorem dew_yield : (60 : ℝ) * 36000 / 2.5e6 = 0.864 := by norm_num

theorem psychrometer : |(22.6 : ℝ) - 0.00066 * 1013 * 5.5 - 18.9| < 0.05 := by
  rw [abs_lt]; constructor <;> norm_num

theorem frost_point : (-8.9 : ℝ) < 272.62 * (-0.756) / (22.46 + 0.756) ∧ (272.62 : ℝ) * (-0.756) / (22.46 + 0.756) < -8.8 := by
  constructor <;> norm_num

end

end WikiPhysics.DewPointBasics
