import WikiPhysics.Basic

/-!
# Vrevsky's laws (חוקי ורבסקי)

Experimental axiom: the benzene/toluene relative volatility at 110.6 °C from
vapour-pressure data (Antoine fit), `α = 2.348`, with **our** bar `± 0.02`.

Theory (first law, integrated Clausius–Clapeyron): starting from
`α(80.1 °C) = 2.601` and `ΔL = L_B − L_T = −3772 J/mol`, the exponent is
`x = −(ΔL/R)(1/383.75 − 1/353.25) = −0.10208…`, and
`α(110.6 °C) = 2.601 · e^{x}`. Bounding `e^{−y}` between `1 − y` and
`1/(1 + y)` (`y = 0.1021`), `vrevsky_first_within_error_bar` shows the
prediction lies inside the bar.

Further checks:
* `first_law_sign`: `ΔL < 0` and `T₂ > T₁` ⟹ the exponent is negative (α falls:
  vapour enriched in the component with the larger heat);
* `margules_azeotrope`: in the one-parameter Margules model,
  `ln r + A(1 − 2x) = 0 ⟺ x = (1 + ln r / A)/2`;
* `second_law_direction`: for `A > 0`, a larger `ln r` gives a larger `x_az`.
-/

namespace WikiPhysics.VrevskyLaws

/-- Measured central value; the error bar `0.02` is ours. -/
axiom alphaMeas : ℝ
axiom alphaMeas_val : alphaMeas = 2.348

def R : ℝ := 8.314
def dL : ℝ := -3772
def T1 : ℝ := 353.25
def T2 : ℝ := 383.75

/-- Clausius–Clapeyron exponent. -/
noncomputable def expo : ℝ := -(dL / R) * (1 / T2 - 1 / T1)

theorem expo_bounds : -0.1022 < expo ∧ expo < -0.1020 := by
  unfold expo dL R T1 T2; constructor <;> norm_num

noncomputable def alphaPred : ℝ := 2.601 * Real.exp expo

theorem vrevsky_first_within_error_bar : |alphaPred - alphaMeas| ≤ 0.02 := by
  obtain ⟨e1, e2⟩ := expo_bounds
  rw [alphaMeas_val]
  -- lower bound: e^x ≥ 1 + x
  have lo : 1 + expo ≤ Real.exp expo := by
    have := Real.add_one_le_exp expo; linarith
  -- upper bound: e^x · e^{-x} = 1 and e^{-x} ≥ 1 - x
  have hpos : 0 < Real.exp expo := Real.exp_pos _
  have h2 : 1 - expo ≤ Real.exp (-expo) := by
    have := Real.add_one_le_exp (-expo); linarith
  have hprod : Real.exp expo * Real.exp (-expo) = 1 := by
    rw [← Real.exp_add]; simp
  have up : Real.exp expo * (1 - expo) ≤ 1 := by
    calc Real.exp expo * (1 - expo) ≤ Real.exp expo * Real.exp (-expo) :=
          mul_le_mul_of_nonneg_left h2 hpos.le
      _ = 1 := hprod
  have up' : Real.exp expo ≤ 1 / 1.1020 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  unfold alphaPred
  rw [abs_le]; constructor <;> nlinarith

theorem first_law_sign (dL' R' t1 t2 : ℝ) (hL : dL' < 0) (hR : 0 < R')
    (h1 : 0 < t1) (h12 : t1 < t2) : -(dL' / R') * (1 / t2 - 1 / t1) < 0 := by
  have hd : 1 / t2 - 1 / t1 < 0 := by
    have : 1 / t2 < 1 / t1 := one_div_lt_one_div_of_lt h1 h12
    linarith
  have hq : 0 < -(dL' / R') := by
    have : dL' / R' < 0 := div_neg_of_neg_of_pos hL hR
    linarith
  exact mul_neg_of_pos_of_neg hq hd

theorem margules_azeotrope (lr A x : ℝ) (hA : A ≠ 0) :
    lr + A * (1 - 2 * x) = 0 ↔ x = (1 + lr / A) / 2 := by
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

theorem second_law_direction (A l1 l2 : ℝ) (hA : 0 < A) (h : l1 < l2) :
    (1 + l1 / A) / 2 < (1 + l2 / A) / 2 := by
  have : l1 / A < l2 / A := div_lt_div_of_pos_right h hA
  linarith

end WikiPhysics.VrevskyLaws
