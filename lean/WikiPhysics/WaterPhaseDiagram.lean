import WikiPhysics.Basic

/-!
# Phase diagram of water (דיאגרמת הפאזות של מים)

Experimental axiom: the ice point (air-saturated water at 101.325 kPa) lies
`0.0100 K` below the triple point (273.15 vs 273.16 K), with **our** bar
`± 0.0002 K`.

Theory: Clausius–Clapeyron for melting, `dT/dp = TΔv/L` with
`L = 333 550 J/kg`, `Δv = 1.00016e-3 − 1.0907e-3 m³/kg`, plus the depression by
dissolved air, `0.0024 K` (an **input**). `ice_point_within_error_bar` shows
the total is inside the bar; `pure_pressure_excluded` shows the pressure effect
alone (0.0075 K) is not.

Further checks:
* `slope`: `dp/dT ∈ (−13.50, −13.48) MPa/K`;
* `skater`: `70·9.81/(0.003·0.2) = 1.1445e6 Pa`, depression `< 0.086 K`;
* `vapour_exponent`: `2.45e6/461.52·(1/273.16 − 1/373.15) ∈ (5.20, 5.21)`;
* `sublimation_ratio`: `(333.55 + 2501)/2501 ∈ (1.133, 1.134)`.
-/

namespace WikiPhysics.WaterPhaseDiagram

axiom icePointDepression : ℝ
axiom icePointDepression_bounds : 0.0098 ≤ icePointDepression ∧ icePointDepression ≤ 0.0102

/-- |dT/dp| in K/Pa. -/
noncomputable def k : ℝ := 273.16 * (1.0907e-3 - 1.00016e-3) / 333550

theorem k_bounds : 7.414e-8 < k ∧ k < 7.416e-8 := by
  unfold k; constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

noncomputable def pressureDepression : ℝ := k * (101325 - 611.657)

theorem pressure_bounds : 0.00746 < pressureDepression ∧ pressureDepression < 0.00748 := by
  obtain ⟨a, b⟩ := k_bounds; unfold pressureDepression; constructor <;> nlinarith

theorem ice_point_within_error_bar : |pressureDepression + 0.0024 - icePointDepression| ≤ 0.0004 := by
  have := pressure_bounds; have := icePointDepression_bounds
  rw [abs_le]; constructor <;> linarith

theorem pure_pressure_excluded : pressureDepression < icePointDepression - 0.002 := by
  have := pressure_bounds; have := icePointDepression_bounds; linarith

theorem slope : -13.50e6 < -(1 / k) ∧ -(1 / k) < -13.48e6 := by
  obtain ⟨a, b⟩ := k_bounds
  have hk : 0 < k := by linarith
  constructor
  · have : 1 / k < 13.50e6 := by rw [div_lt_iff₀ hk]; nlinarith
    linarith
  · have : 13.48e6 < 1 / k := by rw [lt_div_iff₀ hk]; nlinarith
    linarith

theorem skater : (70 * 9.81 / (0.003 * 0.2) : ℝ) = 1.1445e6 ∧ 1.1445e6 * k < 0.086 := by
  constructor
  · norm_num
  · have := k_bounds; nlinarith

theorem vapour_exponent :
    (5.20 : ℝ) < 2.45e6 / 461.52 * (1 / 273.16 - 1 / 373.15) ∧
    (2.45e6 / 461.52 * (1 / 273.16 - 1 / 373.15) : ℝ) < 5.21 := by
  constructor <;> norm_num

theorem sublimation_ratio : (1.133 : ℝ) < (333.55 + 2501) / 2501 ∧ ((333.55 + 2501) / 2501 : ℝ) < 1.134 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.WaterPhaseDiagram
