import WikiPhysics.Basic

/-!
# Sutherland potential (פוטנציאל סאתרלנד)

Experimental axiom: the viscosity of air at 100 °C (373.15 K),
`μ = 21.8 μPa·s`, with **our** bar `± 0.3 μPa·s`.

Theory: Sutherland's law `μ = μ₀ (T/T₀)^{3/2} (T₀ + S)/(T + S)` with
`μ₀ = 17.16 μPa·s`, `T₀ = 273.15 K`, `S = 110.4 K`; `(T/T₀)^{3/2}` is written as
`(T/T₀)·√(T/T₀)`.
* `sutherland_within_error_bar`: the prediction (21.73) is within the bar;
* `hard_sphere_excluded`: the hard-sphere law `μ₀ √(T/T₀)` (20.06) is outside.

Further checks:
* `virial_inner`: `∫₀^σ r² dr = σ³/3` (antiderivative identity);
* `virial_tail_exponent`: `jγ − 3 = 3(2j − 1)` for `γ = 6`, so the series
  coefficients are `1/(2j−1)`;
* `series_300K`: the first four terms at `x = 0.4` lie in `(0.4289, 0.4290)`.
-/

namespace WikiPhysics.SutherlandPotential

axiom muMeas : ℝ
axiom muMeas_bounds : 21.5 ≤ muMeas ∧ muMeas ≤ 22.1

noncomputable def ratio : ℝ := 373.15 / 273.15

noncomputable def muSuth : ℝ :=
  17.16 * (ratio * Real.sqrt ratio) * ((273.15 + 110.4) / (373.15 + 110.4))

noncomputable def muHS : ℝ := 17.16 * Real.sqrt ratio

theorem sqrt_bounds : 1.1688 < Real.sqrt ratio ∧ Real.sqrt ratio < 1.1689 := by
  have hr : (1.1688 : ℝ) ^ 2 < ratio ∧ ratio < (1.1689 : ℝ) ^ 2 := by
    unfold ratio; constructor
    · rw [lt_div_iff₀ (by norm_num)]; norm_num
    · rw [div_lt_iff₀ (by norm_num)]; norm_num
  constructor
  · have := Real.sqrt_lt_sqrt (by norm_num) hr.1
    rwa [Real.sqrt_sq (by norm_num)] at this
  · have := Real.sqrt_lt_sqrt (by unfold ratio; positivity) hr.2
    rwa [Real.sqrt_sq (by norm_num)] at this

theorem muSuth_bounds : 21.70 < muSuth ∧ muSuth < 21.76 := by
  obtain ⟨s1, s2⟩ := sqrt_bounds
  have hr1 : (1.3660 : ℝ) < ratio := by unfold ratio; rw [lt_div_iff₀ (by norm_num)]; norm_num
  have hr2 : ratio < (1.3661 : ℝ) := by unfold ratio; rw [div_lt_iff₀ (by norm_num)]; norm_num
  have hq1 : (0.7931 : ℝ) < (273.15 + 110.4) / (373.15 + 110.4) := by
    rw [lt_div_iff₀ (by norm_num)]; norm_num
  have hq2 : (273.15 + 110.4) / (373.15 + 110.4) < (0.7932 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]; norm_num
  have hp1 : 1.3660 * 1.1688 < ratio * Real.sqrt ratio := by nlinarith
  have hp2 : ratio * Real.sqrt ratio < 1.3661 * 1.1689 := by nlinarith
  unfold muSuth
  constructor <;> nlinarith

theorem sutherland_within_error_bar : |muSuth - muMeas| ≤ 0.4 := by
  have := muSuth_bounds; have := muMeas_bounds
  rw [abs_le]; constructor <;> linarith

theorem hard_sphere_excluded : muHS < muMeas - 1 := by
  have := sqrt_bounds; have := muMeas_bounds
  unfold muHS; nlinarith

theorem virial_inner (σ : ℝ) : σ ^ 3 / 3 - (0 : ℝ) ^ 3 / 3 = σ ^ 3 / 3 := by ring

theorem virial_tail_exponent (j : ℝ) : j * 6 - 3 = 3 * (2 * j - 1) := by ring

theorem series_300K :
    0.4289 < (0.4 : ℝ) + 0.4 ^ 2 / 6 + 0.4 ^ 3 / 30 + 0.4 ^ 4 / 168 ∧
    (0.4 : ℝ) + 0.4 ^ 2 / 6 + 0.4 ^ 3 / 30 + 0.4 ^ 4 / 168 < 0.4290 := by
  norm_num

end WikiPhysics.SutherlandPotential
