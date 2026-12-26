import WikiPhysics.Basic

/-!
# Thermal breakdown (פריצה תרמית)

No experimental axiom. The activation energy (0.5 eV), ambient temperature (300 K), cold
conductance (1 mS) and heat-transfer coefficient (10 mW/K) of the worked example are input
numbers.

Exact checks:
* Semenov's tangency conditions — balance `P = α (T - T₀)` and equal slopes
  `P E/(k T²) = α` — give `(T - T₀) E = k T²`;
* the smaller root `T = (E - √(E² - 4 E k T₀))/(2k)` of `k T² - E T + E T₀ = 0` solves it;
* the approximate critical overheating `k T₀²/E` is 15.5 K for the example
  (`kT₀ = 0.025852 eV`);
* the critical voltage of the example: `U_c² = α ΔT_c / G(T_c)` with `ΔT_c = 17.36 K` and
  `G(T_c) = 2.88 mS` lies between `7.76²` and `7.77²` V².
-/

namespace WikiPhysics.ThermalBreakdown

open Real

theorem semenov_tangency (P α E k T T0 : ℝ) (hT : T ≠ 0) (hα : 0 < α)
    (hbal : P = α * (T - T0)) (hslope : P * E = α * (k * T ^ 2)) :
    (T - T0) * E = k * T ^ 2 := by
  have h : α * ((T - T0) * E) = α * (k * T ^ 2) := by
    rw [← hslope, hbal]; ring
  exact mul_left_cancel₀ hα.ne' h

theorem critical_root (E k T0 : ℝ) (hk : 0 < k) (hdisc : 0 ≤ E ^ 2 - 4 * E * k * T0) :
    let T := (E - √(E ^ 2 - 4 * E * k * T0)) / (2 * k)
    k * T ^ 2 - E * T + E * T0 = 0 := by
  intro T
  have hsq : (√(E ^ 2 - 4 * E * k * T0)) ^ 2 = E ^ 2 - 4 * E * k * T0 := Real.sq_sqrt hdisc
  have hT : T * (2 * k) = E - √(E ^ 2 - 4 * E * k * T0) := by
    show (E - √(E ^ 2 - 4 * E * k * T0)) / (2 * k) * (2 * k) = _
    exact div_mul_cancel₀ _ (by positivity)
  have h4 : 4 * k * (k * T ^ 2 - E * T + E * T0) = 0 := by
    have : 4 * k * (k * T ^ 2 - E * T + E * T0)
        = (T * (2 * k)) ^ 2 - 2 * E * (T * (2 * k)) + 4 * E * k * T0 := by ring
    rw [this, hT]
    linear_combination hsq
  have hk4 : (4 * k) ≠ 0 := by positivity
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hk4
  · exact h

theorem approx_overheating : (0.025852 : ℝ) * 300 / 0.5 = 15.5112 := by norm_num

theorem critical_voltage :
    (7.76 : ℝ) ^ 2 < 0.01 * 17.36 / 2.88e-3 ∧ 0.01 * 17.36 / 2.88e-3 < (7.77 : ℝ) ^ 2 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.ThermalBreakdown
