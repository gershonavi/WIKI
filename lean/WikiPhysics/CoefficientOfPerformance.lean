import WikiPhysics.Basic

/-!
# Coefficient of performance (מקדם ביצוע)

* First law: `COP_heat = COP_cool + 1`.
* Second law: from `Q_H/T_H ≥ Q_C/T_C` the Carnot bounds for cooling and heating are derived,
  and the work balance `W = Q_C (T_H − T_C)/T_C + T_H S_gen`.
* Heat-driven machine: the bound `Q_C/Q_G ≤ (1 − T₀/T_G) · T_C/(T₀ − T_C)`.
* Worked numbers: test point 0/35 °C, heat-exchanger penalty, the R-134a cycle, primary energy,
  the seasonal average and the EER conversion.

**Experimental axiom**: the good test result of a European ground-source heat pump at 0/35 °C,
COP ≈ 4.5 (value quoted in the English article); the bar ±0.3 is **ours**.
`test_below_carnot` proves that it respects the second-law limit and
`second_law_efficiency` that it reaches between 47 % and 55 % of it.
The R-134a enthalpies are approximate values from memory and are used as plain inputs.
-/

namespace WikiPhysics.CoefficientOfPerformance

noncomputable section

theorem heat_eq_cool_add_one (QH QC W : ℝ) (hW : W ≠ 0) (h1 : QH = QC + W) :
    QH / W = QC / W + 1 := by rw [h1]; field_simp

theorem example_kW : |(6.5 : ℝ) / 1.2 - 5.42| < 0.01 ∧ |((6.5 : ℝ) + 1.2) / 1.2 - 6.42| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

/-! ## Carnot bounds -/

theorem carnot_cool (QC W TC TH : ℝ) (hTC : 0 < TC) (hT : TC < TH) (hW : 0 < W)
    (h2 : QC / TC ≤ (QC + W) / TH) : QC / W ≤ TC / (TH - TC) := by
  have hTH : 0 < TH := lt_trans hTC hT
  rw [div_le_div_iff₀ hTC hTH] at h2
  rw [div_le_div_iff₀ hW (by linarith)]
  nlinarith

theorem carnot_heat (QC W TC TH : ℝ) (hTC : 0 < TC) (hT : TC < TH) (hW : 0 < W)
    (h2 : QC / TC ≤ (QC + W) / TH) : (QC + W) / W ≤ TH / (TH - TC) := by
  have h := carnot_cool QC W TC TH hTC hT hW h2
  have hd : TH - TC ≠ 0 := by linarith
  have e1 : (QC + W) / W = QC / W + 1 := by field_simp
  have e2 : TH / (TH - TC) = TC / (TH - TC) + 1 := by field_simp; ring
  rw [e1, e2]; linarith

theorem lost_work (QC W S TC TH : ℝ) (hTC : TC ≠ 0) (hTH : TH ≠ 0)
    (hS : S = (QC + W) / TH - QC / TC) : W = QC * (TH - TC) / TC + TH * S := by
  rw [hS]; field_simp; ring

theorem absorption_bound (QC QG TC T0 TG : ℝ) (hTC : 0 < TC) (h0 : TC < T0) (hG : T0 < TG)
    (hQ : 0 < QG) (h2 : QG / TG + QC / TC ≤ (QG + QC) / T0) :
    QC / QG ≤ (1 - T0 / TG) * (TC / (T0 - TC)) := by
  have hT0 : 0 < T0 := lt_trans hTC h0
  have hTG : 0 < TG := lt_trans hT0 hG
  have hd : 0 < T0 - TC := by linarith
  have key : QC * (T0 - TC) * TG ≤ QG * (TG - T0) * TC := by
    have e1 : QG / TG + QC / TC = (QG * TC + QC * TG) / (TG * TC) := by field_simp
    rw [e1, div_le_div_iff₀ (by positivity) hT0] at h2
    nlinarith
  have e2 : (1 - T0 / TG) * (TC / (T0 - TC)) = (TG - T0) * TC / (TG * (T0 - TC)) := by
    field_simp
  rw [e2, div_le_div_iff₀ hQ (by positivity)]
  nlinarith

/-! ## Test point -/

axiom COP_test : ℝ
axiom COP_test_bar : (pm 4.5 0.3).mem COP_test

def carnotHeat (TH TC : ℝ) : ℝ := TH / (TH - TC)

theorem limit_35 : |carnotHeat 308 273 - 8.8| < 0.001 := by
  unfold carnotHeat; rw [abs_lt]; constructor <;> norm_num
theorem limit_50 : |carnotHeat 323 273 - 6.46| < 0.001 := by
  unfold carnotHeat; rw [abs_lt]; constructor <;> norm_num
theorem limit_exchangers : |carnotHeat 316 265 - 6.2| < 0.01 := by
  unfold carnotHeat; rw [abs_lt]; constructor <;> norm_num

theorem test_below_carnot : COP_test < carnotHeat 308 273 := by
  obtain ⟨_, b⟩ := COP_test_bar
  norm_num at b; unfold carnotHeat; norm_num; linarith

theorem second_law_efficiency :
    0.47 < COP_test / carnotHeat 308 273 ∧ COP_test / carnotHeat 308 273 < 0.55 := by
  obtain ⟨a, b⟩ := COP_test_bar
  norm_num at a b; unfold carnotHeat
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

/-! ## Other worked numbers -/

theorem r134a_ideal : |((399 : ℝ) - 256) / (423 - 399) - 5.96| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num
theorem r134a_real : |((399 : ℝ) - 256) / ((423 - 399) / 0.70) - 4.17| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num
theorem r134a_below_carnot : ((399 : ℝ) - 256) / (423 - 399) < 273 / 40 := by norm_num
theorem absorption_example : |(1 - (308 : ℝ) / 363) * (280 / (308 - 280)) - 1.515| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem primary_energy : (3.5 : ℝ) * 0.40 = 1.4 ∧ (0.95 : ℝ) / 0.40 = 2.375 := by
  constructor <;> norm_num

theorem seasonal_heat : (2000 : ℝ) * 3 + 2500 * 5 + 500 * 8 = 22500 := by norm_num
theorem seasonal_work : (6000 : ℝ) / 5 + 12500 / 4 + 4000 / 2.5 = 5925 := by norm_num
theorem scop : |(22500 : ℝ) / 5925 - 3.80| < 0.01 := by rw [abs_lt]; constructor <;> norm_num
theorem naive_average : ((5 : ℝ) * 2000 + 4 * 2500 + 2.5 * 500) / 5000 = 4.25 := by norm_num
theorem eer : |(12 : ℝ) / 3.412 - 3.52| < 0.01 := by rw [abs_lt]; constructor <;> norm_num
theorem both_sides (QC W : ℝ) (hW : W ≠ 0) : (QC + (QC + W)) / W = 2 * (QC / W) + 1 := by
  field_simp; ring

end

end WikiPhysics.CoefficientOfPerformance
