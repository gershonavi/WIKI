import WikiPhysics.Basic

/-!
# History of radiation protection — residential radon and lung cancer

* Experimental axiom: excess relative risk of lung cancer per 100 Bq/m³ of long-term residential radon,
  pooled European case-control analysis (Darby et al., BMJ 2005): 0.084, 95 % confidence interval
  0.030–0.158. This is a confidence interval of an epidemiological estimate, not a measurement error of a
  physical constant; the bar is used as such.
* "Theory" being tested: the figure of +10 % per 100 Bq/m³ quoted in the article lies inside the interval.
* Excluded at 95 %: no effect (0) and a protective ("hormetic") effect of −5 % per 100 Bq/m³.
* Worked numbers: inverse-square law, effective half-life of iodine-131 in the thyroid, the specific
  activity of natural potassium from the K-40 half-life (with Mathlib's bounds on ln 2), and the risk at
  300 vs 50 Bq/m³.
-/

namespace WikiPhysics.HistoryOfRadiationProtection

axiom beta : ℝ
axiom beta_measured : (Bar.mk 0.030 0.158).mem beta

theorem ten_percent_within_error_bar : (Bar.mk 0.030 0.158).mem (0.10 : ℝ) := by
  constructor <;> norm_num

theorem no_effect_excluded : ¬ (Bar.mk 0.030 0.158).mem (0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem hormesis_excluded : ¬ (Bar.mk 0.030 0.158).mem (-0.05 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Living at 300 instead of 50 Bq/m³ raises the relative risk by 2.5 β: between 7.5 % and 39.5 %. -/
theorem home_example : 0.075 ≤ 2.5 * beta ∧ 2.5 * beta ≤ 0.395 := by
  obtain ⟨h1, h2⟩ := beta_measured
  change (0.030:ℝ) ≤ beta at h1
  change beta ≤ (0.158:ℝ) at h2
  constructor <;> linarith

/-- Inverse square: doubling the distance divides the dose rate by four. -/
theorem inverse_square (k r : ℝ) (hr : 0 < r) : k / (2 * r) ^ 2 = (k / r ^ 2) / 4 := by
  have : r ≠ 0 := ne_of_gt hr
  field_simp
  try ring

/-- Effective half-life of I-131 in the thyroid, 1/(1/8.02 + 1/80) days: between 7.28 and 7.30. -/
theorem effective_half_life : (7.28 : ℝ) < 1 / (1 / 8.02 + 1 / 80) ∧ (1 / (1 / 8.02 + 1 / 80) : ℝ) < 7.30 := by
  constructor <;> norm_num

/-- Discharge criterion: 250 MBq × 0.06 μSv m²/(MBq h) / (2 m)² = 3.75 μSv/h. -/
theorem discharge : (250 * 0.06 / 2 ^ 2 : ℝ) = 3.75 := by norm_num

/-- K-40: A = ln 2 / T · N per gram of natural potassium lies between 31.6 and 31.8 Bq/g. -/
theorem potassium_activity :
    31.6 < Real.log 2 / (1.248e9 * 3.15576e7) * (1.17e-4 * 6.02214076e23 / 39.0983) ∧
    Real.log 2 / (1.248e9 * 3.15576e7) * (1.17e-4 * 6.02214076e23 / 39.0983) < 31.8 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.HistoryOfRadiationProtection
