import WikiPhysics.Basic

/-!
# Heat pump and refrigeration cycle

Checks for the Hebrew article "מחזור משאבת חום וקירור":

* first law over a cycle, `W + Q_L + Q_H = 0`, gives `COP_HP = 1 + COP_R`;
* reversed Carnot: `Q_L/T_L = |Q_H|/T_H` gives `COP_R = T_L/(T_H − T_L)` and
  `COP_HP = T_H/(T_H − T_L) = 1/(1 − T_L/T_H)`;
* numbers: 0 → 45 °C, Carnot COP_R = 6.07 and COP_HP = 7.07; the ideal propane cycle
  (enthalpies 574.866, 629.776, 321.790 kJ/kg) gives COP_R = 4.61 and COP_HP = 5.61, below Carnot;
* reversed Brayton with `T₂ = rT₁`, `T₃ = rT₄`: `COP = 1/(r − 1) = T₁/(T₂ − T₁)`, smaller than the Carnot
  value `T₁/(T₃ − T₁)` between the cold space and the ambient, because `T₂ > T₃`;
* ideal absorption refrigerator: from `Q_G + Q_L = Q₀` and `Q_G/T_G + Q_L/T_L = Q₀/T₀`,
  `COP = Q_L/Q_G = (1 − T₀/T_G) T_L/(T₀ − T_L)`; for 120/35/5 °C it is 1.99–2.01.
-/

namespace WikiPhysics.HeatPumpCycle

theorem cop_hp_eq (W QL QH : ℝ) (hW : W ≠ 0) (h : W + QL + QH = 0) : -QH / W = 1 + QL / W := by
  have : -QH = W + QL := by linarith
  rw [this, add_div, div_self hW]

theorem carnot_cop_r (TL TH QL QHa : ℝ) (hL : 0 < TL) (hH : TL < TH) (hQ : 0 < QL)
    (h : QL / TL = QHa / TH) : QL / (QHa - QL) = TL / (TH - TL) := by
  have hTH : 0 < TH := by linarith
  rw [div_eq_div_iff hL.ne' hTH.ne'] at h
  have hQa : QHa = QL * TH / TL := by rw [eq_div_iff hL.ne']; linarith
  have hden : QHa - QL = QL * (TH - TL) / TL := by
    rw [hQa, eq_div_iff hL.ne', sub_mul, div_mul_cancel₀ _ hL.ne']; ring
  rw [hden, div_div_eq_mul_div, mul_div_mul_left _ _ hQ.ne']

theorem carnot_cop_hp (TL TH : ℝ) (hL : 0 < TL) (hH : TL < TH) :
    TH / (TH - TL) = 1 / (1 - TL / TH) ∧ TH / (TH - TL) = 1 + TL / (TH - TL) := by
  have hTH : 0 < TH := by linarith
  have h1 : TH - TL ≠ 0 := by linarith
  constructor
  · field_simp
  · field_simp; ring

theorem carnot_numbers : (273.15 : ℝ) / (318.15 - 273.15) = 6.07 ∧ (318.15 : ℝ) / (318.15 - 273.15) = 7.07 := by
  norm_num

/-- Ideal propane cycle between 0 °C and 45 °C (enthalpies in kJ/kg from the reference equation of state). -/
theorem r290_cop : (4.60 : ℝ) < (574.866 - 321.790) / (629.776 - 574.866) ∧
    (574.866 - 321.790) / (629.776 - 574.866) < (4.62 : ℝ) ∧
    (574.866 - 321.790) / (629.776 - 574.866) < (6.07 : ℝ) := by
  norm_num

/-- Reversed Brayton cycle. -/
theorem brayton_cop (T1 T4 r : ℝ) (h14 : T1 ≠ T4) (hr : r ≠ 1) :
    (T1 - T4) / ((r * T1 - T1) - (r * T4 - T4)) = 1 / (r - 1) := by
  have h1 : T1 - T4 ≠ 0 := sub_ne_zero.mpr h14
  have h2 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  rw [show (r * T1 - T1) - (r * T4 - T4) = (r - 1) * (T1 - T4) by ring]
  field_simp

theorem brayton_below_carnot (T1 T2 T3 : ℝ) (h1 : 0 < T1) (h13 : T1 < T3) (h32 : T3 < T2) :
    T1 / (T2 - T1) < T1 / (T3 - T1) := by
  apply div_lt_div_of_pos_left h1 (by linarith) (by linarith)

/-- Ideal absorption refrigerator from the first and second laws. -/
theorem absorption_cop (TG T0 TL QG QL Q0 : ℝ) (hG : 0 < TG) (h0 : 0 < T0) (hL : 0 < TL)
    (hL0 : TL < T0) (hQG : QG ≠ 0)
    (e1 : QG + QL = Q0) (e2 : QG / TG + QL / TL = Q0 / T0) :
    QL / QG = (1 - T0 / TG) * TL / (T0 - TL) := by
  have hd : T0 - TL ≠ 0 := by linarith
  rw [← e1] at e2
  field_simp at e2
  have key : QL * (TG * (T0 - TL)) = QG * (TL * (TG - T0)) := by linarith
  rw [div_eq_iff hQG]
  field_simp
  linarith [key]

theorem absorption_example : (1.99 : ℝ) < (1 - 308.15 / 393.15) * 278.15 / (308.15 - 278.15) ∧
    (1 - 308.15 / 393.15) * 278.15 / (308.15 - 278.15) < (2.01 : ℝ) := by
  norm_num

end WikiPhysics.HeatPumpCycle
