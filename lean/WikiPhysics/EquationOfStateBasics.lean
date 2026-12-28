import Mathlib

/-!
# Equation of state — משוואת מצב

* `critical_first`, `critical_second`, `critical_pressure`: V = 3b, RT = 8a/(27b) satisfy both critical conditions of the van der Waals
  equation, and the pressure is a/(27b²). `critical_ratio`: p_c V_c/(R T_c) = 3/8.
* `three_eighths_excluded`: the measured critical ratio of CO₂ (axiom: 0.274 ± 0.003, OUR bar) excludes 3/8.
* `boyle_nitrogen`: a/(Rb) for N₂ is 425–427 K; `boyle_too_high`: the measured Boyle temperature (axiom: 327 ± 3 K, OUR bar) is more than
  90 K lower. Both axioms are rounded literature values.
* `carbon_dioxide`, `co2_critical_temperature`, `tyre`, `bottle`, `deep_sea`, `sun_centre`, `sound`: the worked numbers.
-/

namespace WikiPhysics.EquationOfStateBasics

noncomputable section

/-- van der Waals pressure with t = R·T -/
def vdw (a b t V : ℝ) : ℝ := t / (V - b) - a / V ^ 2

theorem critical_first (a b : ℝ) (hb : b ≠ 0) : (8 * a / (27 * b)) / (3 * b - b) ^ 2 = 2 * a / (3 * b) ^ 3 := by
  have h : 3 * b - b = 2 * b := by ring
  rw [h]
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

theorem critical_second (a b : ℝ) (hb : b ≠ 0) : 2 * (8 * a / (27 * b)) / (3 * b - b) ^ 3 = 6 * a / (3 * b) ^ 4 := by
  have h : 3 * b - b = 2 * b := by ring
  rw [h]
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

theorem critical_pressure (a b : ℝ) (hb : b ≠ 0) : vdw a b (8 * a / (27 * b)) (3 * b) = a / (27 * b ^ 2) := by
  unfold vdw
  have h : 3 * b - b = 2 * b := by ring
  rw [h]
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

theorem critical_ratio (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : (a / (27 * b ^ 2)) * (3 * b) / (8 * a / (27 * b)) = 3 / 8 := by
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

axiom criticalRatioCO2 : ℝ
axiom criticalRatioCO2_bar : |criticalRatioCO2 - 0.274| ≤ 0.003

theorem three_eighths_excluded : 0.09 < 3 / 8 - criticalRatioCO2 := by
  have h := abs_le.mp criticalRatioCO2_bar
  linarith [h.2]

theorem boyle_nitrogen : (425 : ℝ) < 0.137 / (8.314462 * 3.87e-5) ∧ (0.137 : ℝ) / (8.314462 * 3.87e-5) < 427 := by
  constructor <;> norm_num

axiom boyleN2 : ℝ
axiom boyleN2_bar : |boyleN2 - 327| ≤ 3

theorem boyle_too_high : 90 < 0.137 / (8.314462 * 3.87e-5) - boyleN2 := by
  have h := abs_le.mp boyleN2_bar
  linarith [h.2, boyle_nitrogen.1]

theorem carbon_dioxide : (39.9e5 : ℝ) < vdw 0.364 4.267e-5 (8.314462 * 300) 5e-4 ∧ vdw 0.364 4.267e-5 (8.314462 * 300) 5e-4 < 40.0e5 ∧
    (49.8e5 : ℝ) < 8.314462 * 300 / 5e-4 ∧ (8.314462 : ℝ) * 300 / 5e-4 < 49.9e5 := by
  unfold vdw; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem co2_critical_temperature : (303.9 : ℝ) < 8 * 0.364 / (27 * 8.314462 * 4.267e-5) ∧
    (8 : ℝ) * 0.364 / (27 * 8.314462 * 4.267e-5) < 304.1 := by constructor <;> norm_num

theorem tyre : (0.51 : ℝ) < 5 * 101325 * 0.0025 / (8.314 * 293) ∧ (5 : ℝ) * 101325 * 0.0025 / (8.314 * 293) < 0.53 ∧
    (5.6 : ℝ) < 5 * (333 / 293) ∧ (5 : ℝ) * (333 / 293) < 5.7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem bottle : (4.5e5 : ℝ) < 2.1e-4 / 4.6e-10 ∧ (2.1e-4 : ℝ) / 4.6e-10 < 4.6e5 := by constructor <;> norm_num

theorem deep_sea : (0.018 : ℝ) < 1025 * 9.81 * 4000 / 2.2e9 ∧ (1025 : ℝ) * 9.81 * 4000 / 2.2e9 < 0.019 := by constructor <;> norm_num

theorem sun_centre : (3.1e16 : ℝ) < 1.5e5 * 8.314 * 1.57e7 / 0.62e-3 ∧ (1.5e5 : ℝ) * 8.314 * 1.57e7 / 0.62e-3 < 3.2e16 := by
  constructor <;> norm_num

theorem sound : (347 : ℝ) ^ 2 < 1.4 * 8.314 * 300 / 0.02897 ∧ (1.4 : ℝ) * 8.314 * 300 / 0.02897 < 348 ^ 2 := by constructor <;> norm_num

end

end WikiPhysics.EquationOfStateBasics
