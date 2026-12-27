import Mathlib

/-!
# Ergosphere — ארגוספרה

Units G = c = M = 1.
* `static_limit_root`: r = 1 + √(1 − a²cos²θ) solves r² − 2r + a²cos²θ = 0.
* `static_limit_outside`: the static limit lies outside the horizon, with equality at the poles.
* `equator_radius`: at the equator the static limit is at r = 2 for every spin.
* `drag_example`: at a = 0.9, r = 1.6 both limiting angular velocities are positive (0.162 to 0.352).
* `product_sign`: if g_tt > 0 the two limiting angular velocities have the same sign.
* `split_gain_iff`: ½(E₀ + √(E₀² + g)) > E₀ exactly when g > 0.
* `max_gain_extremal`: ½(√2 − 1) lies between 0.207 and 0.2072.
* `superradiance`: N(ω − mΩ) ≥ 0 and ω < mΩ force N ≤ 0.
* `vortex_example`: horizon 2 and ergosphere radius 5/2.
* `GW150914_ergosphere_thickness`: with the measured spin the equatorial thickness is 0.19 to 0.31.
* `vortex_amplification_positive`: the measured amplification excludes zero.

Experimental axioms: final spin of GW150914, 0.67 (+0.05, −0.07), 90% interval, LIGO–Virgo 2016
(quoted from memory); largest amplification in a draining vortex 14 ± 8 per cent, Torres et al. 2017.
Not proved here: the Kerr metric itself and the area theorem, which are taken as given.
-/

namespace WikiPhysics.Ergosphere

noncomputable section

/-- static limit, with y = a² cos²θ -/
def rE (y : ℝ) : ℝ := 1 + √(1 - y)

theorem static_limit_root (y : ℝ) (h : y ≤ 1) : rE y ^ 2 - 2 * rE y + y = 0 := by
  have e : √(1 - y) ^ 2 = 1 - y := Real.sq_sqrt (by linarith)
  unfold rE
  linear_combination e

/-- the horizon is rE (a²); since a² cos²θ ≤ a² the static limit is outside it -/
theorem static_limit_outside (a c : ℝ) (hc : c ^ 2 ≤ 1) : rE (a ^ 2) ≤ rE (a ^ 2 * c ^ 2) := by
  unfold rE
  have h : a ^ 2 * c ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
  have := Real.sqrt_le_sqrt (show 1 - a ^ 2 ≤ 1 - a ^ 2 * c ^ 2 by linarith)
  linarith

theorem equator_radius : rE 0 = 2 := by
  unfold rE; rw [sub_zero, Real.sqrt_one]; norm_num

theorem extremal_horizon : rE 1 = 1 := by
  unfold rE; rw [sub_self, Real.sqrt_zero]; norm_num

theorem drag_metric : (-1 + 2 / 1.6 : ℝ) = 0.25 ∧ (2 * 0.9 / 1.6 : ℝ) = 1.125 ∧
    (1.6 ^ 2 + 0.9 ^ 2 + 2 * 0.9 ^ 2 / 1.6 : ℝ) = 4.3825 ∧
    (1.6 ^ 2 - 2 * 1.6 + 0.9 ^ 2 : ℝ) = 0.17 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- the quadratic g_tt + 2Ω g_tφ + Ω² g_φφ is positive at 0, 0.162, 0.352 and negative at 0.26 -/
theorem drag_example :
    (0 : ℝ) < 0.25 - 2 * 0.162 * 1.125 + 0.162 ^ 2 * 4.3825 ∧
    0.25 - 2 * 0.26 * 1.125 + 0.26 ^ 2 * 4.3825 < (0 : ℝ) ∧
    (0 : ℝ) < 0.25 - 2 * 0.352 * 1.125 + 0.352 ^ 2 * 4.3825 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem product_sign (w1 w2 gtt gpp : ℝ) (h : w1 * w2 = gtt / gpp) (h1 : 0 < gtt) (h2 : 0 < gpp)
    (hp : 0 < w2) : 0 < w1 := by
  have h3 : 0 < w1 * w2 := by rw [h]; exact div_pos h1 h2
  exact (pos_iff_pos_of_mul_pos h3).mpr hp

/-- energy of the better photon from a split at a turning point -/
def E1 (E0 g : ℝ) : ℝ := (E0 + √(E0 ^ 2 + g)) / 2

theorem split_gain_iff (E0 g : ℝ) (h : 0 < E0) : E0 < E1 E0 g ↔ 0 < g := by
  unfold E1
  have k : E0 < (E0 + √(E0 ^ 2 + g)) / 2 ↔ E0 < √(E0 ^ 2 + g) := by
    constructor <;> intro q <;> linarith
  rw [k, Real.lt_sqrt h.le]
  constructor <;> intro q <;> linarith

theorem max_gain_extremal : (0.207 : ℝ) < (√2 - 1) / 2 ∧ (√2 - 1) / 2 < (0.2072 : ℝ) := by
  have a : (1.414 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : √2 < (1.4143 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem superradiance (N w m Om : ℝ) (h : 0 ≤ N * (w - m * Om)) (hw : w < m * Om) : N ≤ 0 := by
  by_contra hN
  push_neg at hN
  have : N * (w - m * Om) < 0 := mul_neg_of_pos_of_neg hN (by linarith)
  linarith

theorem vortex_example : √((3 : ℝ) ^ 2 + 4 ^ 2) / 2 = 5 / 2 ∧ (4 : ℝ) / 2 = 2 := by
  constructor
  · rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · norm_num

axiom chi : ℝ
/-- final spin of GW150914 -/
axiom chi_bar : (0.60 : ℝ) ≤ chi ∧ chi ≤ (0.72 : ℝ)

theorem GW150914_ergosphere_thickness :
    (0.19 : ℝ) < rE 0 - rE (chi ^ 2) ∧ rE 0 - rE (chi ^ 2) < (0.31 : ℝ) := by
  obtain ⟨l, u⟩ := chi_bar
  have h1 : (0.36 : ℝ) ≤ chi ^ 2 := by nlinarith
  have h2 : chi ^ 2 ≤ (0.5184 : ℝ) := by nlinarith
  have a : (0.69 : ℝ) < √(1 - chi ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  have b : √(1 - chi ^ 2) < (0.81 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  rw [equator_radius]
  unfold rE
  constructor <;> linarith

axiom amp : ℝ
/-- Torres et al. 2017: 0.14 ± 0.08 -/
axiom amp_bar : |amp - 0.14| ≤ 0.08

theorem vortex_amplification_positive : 0 < amp := by
  have := (abs_le.mp amp_bar).1
  linarith

end

end WikiPhysics.Ergosphere
