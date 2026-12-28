import Mathlib

/-!
# Dark energy — אנרגיה אפלה

* `dilution`: ρ = C·a^(−3(1+w)) satisfies a·ρ' = −3(1+w)ρ.
* `acceleration_condition`: for ρ > 0, −(ρ + 3wρ) > 0 exactly when w < −1/3.
* `acceleration_start`, `equality`: (1+z)³ = 2·0.69/0.31 and 0.69/0.31.
* `deceleration_within_error_bar`: with the Planck 2018 value (axiom: Ω_Λ = 0.685 ± 0.007, published bar) in a flat universe,
  q = ½(1 − Ω_Λ) − Ω_Λ is between −0.54 and −0.51; `decelerating_excluded`.
* `critical_density`, `inside_orbit`, `flux_ratio`, `quintessence`, `gravitational_waves`: the worked numbers.
* `matter_only_integral`: d/dz of 2(1 − 1/√(1+z)) written with s = √(1+z): the numerical value 0.367 at z = 0.5.
-/

namespace WikiPhysics.DarkEnergyBasics

noncomputable section

theorem dilution (C w a : ℝ) (ha : 0 < a) :
    ∃ d, HasDerivAt (fun x : ℝ => C * x ^ (-(3 * (1 + w)))) d a ∧ a * d = -(3 * (1 + w)) * (C * a ^ (-(3 * (1 + w)))) := by
  refine ⟨_, (Real.hasDerivAt_rpow_const (p := -(3 * (1 + w))) (Or.inl ha.ne')).const_mul C, ?_⟩
  rw [Real.rpow_sub_one ha.ne']
  have h : a * (a ^ (-(3 * (1 + w))) / a) = a ^ (-(3 * (1 + w))) := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ ha.ne']
  linear_combination (-(3 * (1 + w)) * C) * h

theorem acceleration_condition (ρ w : ℝ) (hρ : 0 < ρ) : 0 < -(ρ + 3 * (w * ρ)) ↔ w < -(1 / 3) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith
  · intro h; nlinarith

theorem acceleration_start : (1.644 : ℝ) ^ 3 < 2 * 0.69 / 0.31 ∧ (2 : ℝ) * 0.69 / 0.31 < 1.646 ^ 3 := by
  constructor <;> norm_num

theorem equality : (1.305 : ℝ) ^ 3 < 0.69 / 0.31 ∧ (0.69 : ℝ) / 0.31 < 1.306 ^ 3 := by constructor <;> norm_num

/-- fraction of dark energy (Planck 2018) -/
axiom omegaL : ℝ
axiom omegaL_bar : |omegaL - 0.685| ≤ 0.007

def q : ℝ := 1 / 2 * (1 - omegaL) - omegaL

theorem deceleration_within_error_bar : -0.54 < q ∧ q < -0.51 := by
  have h := abs_le.mp omegaL_bar
  unfold q
  constructor <;> linarith [h.1, h.2]

theorem decelerating_excluded : ¬ (0 ≤ q) := by
  have h := deceleration_within_error_bar.2
  intro h2; linarith

theorem critical_density :
    (8.6e-27 : ℝ) < 3 * (67.7e3 / 3.0857e22) ^ 2 / (8 * Real.pi * 6.6743e-11) ∧
      3 * (67.7e3 / 3.0857e22) ^ 2 / (8 * Real.pi * 6.6743e-11) < (8.62e-27 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num; linarith

theorem inside_orbit : (8.2e7 : ℝ) < 5.94e-27 * (4 / 3 * Real.pi * 1.496e11 ^ 3) ∧
    5.94e-27 * (4 / 3 * Real.pi * 1.496e11 ^ 3) < (8.4e7 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> norm_num <;> linarith

theorem matter_only_integral : (0.8164 : ℝ) ^ 2 < 1 / 1.5 ∧ (1 : ℝ) / 1.5 < 0.8165 ^ 2 ∧ |2 * (1 - (0.8165 : ℝ)) - 0.367| < 0.0001 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem flux_ratio : (0.69 : ℝ) < (2440 / 2920) ^ 2 ∧ ((2440 : ℝ) / 2920) ^ 2 < 0.70 := by constructor <;> norm_num

theorem quintessence : (-0.905 : ℝ) < (0.05 - 1) / (0.05 + 1) ∧ ((0.05 : ℝ) - 1) / (0.05 + 1) < -0.904 := by
  constructor <;> norm_num

theorem gravitational_waves : (4.0e-16 : ℝ) < 1.7 / (1.3e8 * 3.16e7) ∧ (1.7 : ℝ) / (1.3e8 * 3.16e7) < 4.2e-16 := by
  constructor <;> norm_num

end

end WikiPhysics.DarkEnergyBasics
