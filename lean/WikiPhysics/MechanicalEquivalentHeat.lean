import WikiPhysics.Basic

/-!
# Mechanical equivalent of heat (השקול המכני של החום)

Experimental axiom: Joule's 1850 paddle-wheel result, `772.692 ft·lbf/BTU`,
with **our** bar `± 0.1%` (`[771.92, 773.47]`). Converted with exact unit
definitions (`1 ft·lbf = 1.3558179483 J`, `1 BTU ↔ 453.59237·5/9 cal`),
`joule_1850_bounds` gives `J ∈ (4.150, 4.165) J/cal`.

Honest outcome: `joule_excluded_by_modern` shows that the modern 15 °C calorie,
`4.1855 J/cal`, lies **outside** this bar: Joule's value is ~0.7% low
(thermometer-scale calibration, corrected by Rowland).

Further checks:
* `mayer_air`: `0.2870 / (0.2398·(1 − 1/1.4)) ∈ (4.18, 4.20)`;
* `paddle_example`: `2·13·9.81·1.6·20 / (6000·4.1855) ∈ (0.324, 0.326)` K;
* `waterfall`: `9.81·100/4185.5 ∈ (0.234, 0.235)` K.
-/

namespace WikiPhysics.MechanicalEquivalentHeat

axiom joule1850 : ℝ
axiom joule1850_bounds : 771.92 ≤ joule1850 ∧ joule1850 ≤ 773.47

noncomputable def Jcal : ℝ := joule1850 * 1.3558179483 / (453.59237 * 5 / 9)

theorem joule_1850_bounds : 4.150 < Jcal ∧ Jcal < 4.165 := by
  obtain ⟨a, b⟩ := joule1850_bounds
  unfold Jcal
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem joule_excluded_by_modern : Jcal < 4.1855 - 0.02 := by
  have := joule_1850_bounds; linarith

theorem mayer_air :
    (4.18 : ℝ) < 0.2870 / (0.2398 * (1 - 1 / 1.4)) ∧ (0.2870 / (0.2398 * (1 - 1 / 1.4)) : ℝ) < 4.20 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem paddle_example :
    (0.324 : ℝ) < 2 * 13 * 9.81 * 1.6 * 20 / (6000 * 4.1855) ∧
    (2 * 13 * 9.81 * 1.6 * 20 / (6000 * 4.1855) : ℝ) < 0.326 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem waterfall : (0.234 : ℝ) < 9.81 * 100 / 4185.5 ∧ (9.81 * 100 / 4185.5 : ℝ) < 0.235 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.MechanicalEquivalentHeat
