import WikiPhysics.Basic

/-!
# Vapor pressure — לחץ אדים

* `ethanol_bp`: axiom, normal boiling point of ethanol 78.32 °C. The source gives no uncertainty; the bar ±0.05 °C is OURS.
  `antoine_within_error_bar`: the temperature at which the Antoine exponent equals 2.880814 (= log₁₀ 760, rounded) lies in the bar.
* `clausius_two_points`: L from two pressures, algebraically. `solid_liquid`: the common heat of vaporisation cancels.
* `raoult_two_steps`, `boiling_elevation`, `poynting_term`, `knudsen_square`: the worked numbers.
* The pressures in the tables are quoted values; logarithms and square roots of the examples are only checked where stated.
-/

namespace WikiPhysics.VaporPressureGeneral

noncomputable section

theorem clausius_two_points (l L R T1 T2 : ℝ) (hR : R ≠ 0) (hT : 1 / T1 - 1 / T2 ≠ 0)
    (h : l = L / R * (1 / T1 - 1 / T2)) : L = R * l / (1 / T1 - 1 / T2) := by
  rw [eq_div_iff hT, h]
  have : R * (L / R * (1 / T1 - 1 / T2)) = (R * (L / R)) * (1 / T1 - 1 / T2) := by ring
  rw [this, mul_div_cancel₀ _ hR]

/-- ln p_s and ln p_l start from the same value at the melting point -/
theorem solid_liquid (k L Lf R T Tm : ℝ) :
    (k - (L + Lf) / R * (1 / T - 1 / Tm)) - (k - L / R * (1 / T - 1 / Tm)) = -(Lf / R) * (1 / T - 1 / Tm) := by
  ring

theorem ice : |(-(6010 / 8.314) * (1 / 263.15 - 1 / 273.15) : ℝ) - (-0.1006)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

def antoineT : ℝ := 1642.89 / (8.20417 - 2.880814) - 230.3

axiom ethanolBP : ℝ
axiom ethanol_bp : |ethanolBP - 78.32| ≤ 0.05

theorem antoine_within_error_bar : |antoineT - 78.32| ≤ 0.05 := by
  unfold antoineT; rw [abs_le]; constructor <;> norm_num

theorem raoult_two_steps : (0.5 : ℝ) * 12 + 0.5 * 4 = 8 ∧ (0.5 * 12 / 8 : ℝ) = 0.75 ∧
    (0.75 * 12 / (0.75 * 12 + 0.25 * 4) : ℝ) = 0.9 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem raoult_general (x p1 p2 : ℝ) : x * p1 + (1 - x) * p2 = p2 + x * (p1 - p2) := by ring

theorem boiling_elevation : |(1 / (1000 / 18.015 + 1) / (40660 / (8.314 * 373.15 ^ 2)) : ℝ) - 0.504| < 0.002 := by
  rw [abs_lt]; constructor <;> norm_num

theorem saturated_air : |(2339 * 0.018015 / (8.314 * 293.15) : ℝ) - 0.0173| < 0.0001 ∧
    |(1 * 0.2006 / (8.314 * 315) : ℝ) - 7.7e-5| < 0.1e-5 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem poynting_term : |(1.805e-5 * 101325 / (8.314 * 293.15) : ℝ) - 7.5e-4| < 0.01e-4 := by
  rw [abs_lt]; constructor <;> norm_num

/-- square of the Knudsen-cell pressure in the example, between 0.99² and 1.01² -/
theorem knudsen_square : 0.99 ^ 2 < (1.26e-5 / (1e-6 * 3600)) ^ 2 * (2 * Real.pi * 8.314 * 315 / 0.2006) ∧
    (1.26e-5 / (1e-6 * 3600)) ^ 2 * (2 * Real.pi * 8.314 * 315 / 0.2006) < 1.01 ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · norm_num at h1 ⊢; linarith
  · norm_num at h2 ⊢; linarith

end

end WikiPhysics.VaporPressureGeneral
