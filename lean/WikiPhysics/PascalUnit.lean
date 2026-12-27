import WikiPhysics.Basic

/-!
# Pascal (unit) — פסקל (יחידת מידה)

* `mmHg`: 13595.1·9.80665·0.001 is between 133.322 and 133.323 Pa; `torr`: so is 101325/760, and the two differ
  by less than 0.0001 Pa. `psi`: 4.4482216152605/0.0254² is between 6894.75 and 6894.76.
* `tyre`, `blood_pressure`, `standing`, `wire`: the worked conversions.
* `molar_volume`: R·273.15/101325 is between 0.02241 and 0.02242 m³ (exact R).
* `sound_level`: 1 Pa is 50000 = 10⁵/2 times 20 μPa, and log₁₀ 2 lies between 59/196 and 28/93
  (10⁵⁹ < 2¹⁹⁶, 2⁹³ < 10²⁸), so the level is between 93.97 and 93.98 dB.
* `sea_water`: 1025·9.80665·10 is between 100.5 and 100.6 kPa.
No experimental axiom: conversions are exact by definition; densities are entered as conventional values.
-/

namespace WikiPhysics.PascalUnit

noncomputable section

theorem mmHg : (133.322 : ℝ) < 13595.1 * 9.80665 * 0.001 ∧ 13595.1 * 9.80665 * 0.001 < (133.323 : ℝ) := by
  constructor <;> norm_num

theorem torr : (133.322 : ℝ) < 101325 / 760 ∧ 101325 / 760 < (133.323 : ℝ) ∧
    |(13595.1 * 9.80665 * 0.001 : ℝ) - 101325 / 760| < 0.0001 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem psi : (6894.75 : ℝ) < 4.4482216152605 / 0.0254 ^ 2 ∧
    4.4482216152605 / 0.0254 ^ 2 < (6894.76 : ℝ) := by
  constructor <;> norm_num

theorem tyre : (220 : ℝ) < 32 * 6.89476 ∧ 32 * 6.89476 < (221 : ℝ) := by
  constructor <;> norm_num

theorem blood_pressure : (15.9 : ℝ) < 120 * 0.133322 ∧ 120 * 0.133322 < (16.0 : ℝ) ∧
    (10.6 : ℝ) < 80 * 0.133322 ∧ 80 * 0.133322 < (10.7 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem standing : (600 : ℝ) / 0.03 = 20000 ∧ (600 : ℝ) / 0.3 = 2000 ∧ (600 : ℝ) / 0.0001 = 6000000 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem wire : 636 < 500 / (Real.pi / 4 * 1 ^ 2) ∧ 500 / (Real.pi / 4 * 1 ^ 2) < 637 := by
  have a : (3.1415 : ℝ) < Real.pi := by have := Real.pi_gt_d4; linarith
  have b : Real.pi < 3.1416 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem molar_volume : 0.02241 < R * 273.15 / 101325 ∧ R * 273.15 / 101325 < 0.02242 := by
  unfold R kB NA; constructor <;> norm_num

theorem log10_two : 59 / 196 < Real.logb 10 2 ∧ Real.logb 10 2 < 28 / 93 := by
  have t : Real.logb 10 ((10 : ℝ) ^ 59) < Real.logb 10 ((2 : ℝ) ^ 196) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have u : Real.logb 10 ((2 : ℝ) ^ 93) < Real.logb 10 ((10 : ℝ) ^ 28) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at t u
  push_cast at t u
  constructor <;> linarith

theorem sound_level :
    (1 : ℝ) / (20 / 1000000) = 10 ^ 5 / 2 ∧ 93.97 < 20 * (5 - Real.logb 10 2) ∧
      20 * (5 - Real.logb 10 2) < 93.98 := by
  obtain ⟨a, b⟩ := log10_two
  refine ⟨by norm_num, by linarith, by linarith⟩

theorem sea_water : (100500 : ℝ) < 1025 * 9.80665 * 10 ∧ 1025 * 9.80665 * 10 < (100600 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.PascalUnit
