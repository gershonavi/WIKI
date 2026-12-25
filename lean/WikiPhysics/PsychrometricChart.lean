import WikiPhysics.Basic

/-!
# Psychrometric chart (דיאגרמה פסיכרומטרית)

**No experimental axiom**: the chart's formulas are checked; the saturation
pressure `p_s(30 °C) = 4.247 kPa` (IAPWS) is an input.

* `molar_ratio`: `18.015/28.965 ∈ (0.6219, 0.6220)`;
* `humidity_ratio`: `0.622·2.124/(101.325 − 2.124) ∈ (0.01331, 0.01332)`;
* `enthalpy`: with that `w`, `1.006·30 + w(2501 + 1.86·30) ∈ (64.2, 64.3)` kJ/kg;
* `coil_load`: `64.22 − 39.23 = 24.99` kJ/kg and condensate
  `13.31 − 9.95 = 3.36` g/kg;
* `w_increasing`: `w = 0.622 p_v/(p − p_v)` increases with `p_v` (for
  `0 ≤ p_v < p`), so a horizontal line on the chart is constant vapour pressure.
-/

namespace WikiPhysics.PsychrometricChart

theorem molar_ratio : (0.6219 : ℝ) < 18.015 / 28.965 ∧ (18.015 / 28.965 : ℝ) < 0.6220 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem humidity_ratio :
    (0.01331 : ℝ) < 0.622 * 2.124 / (101.325 - 2.124) ∧
    (0.622 * 2.124 / (101.325 - 2.124) : ℝ) < 0.01332 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem enthalpy (w : ℝ) (h1 : 0.01331 < w) (h2 : w < 0.01332) :
    64.2 < 1.006 * 30 + w * (2501 + 1.86 * 30) ∧ 1.006 * 30 + w * (2501 + 1.86 * 30) < 64.3 := by
  constructor <;> nlinarith

theorem coil_load : (64.22 : ℝ) - 39.23 = 24.99 ∧ (13.31 : ℝ) - 9.95 = 3.36 := by norm_num

theorem w_increasing (p a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < p) :
    0.622 * a / (p - a) < 0.622 * b / (p - b) := by
  have h1 : 0 < p - a := by linarith
  have h2 : 0 < p - b := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

end WikiPhysics.PsychrometricChart
