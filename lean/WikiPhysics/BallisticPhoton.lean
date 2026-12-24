import WikiPhysics.Basic

/-!
# Ballistic photons — exponential attenuation, photon budget and coherence gating

No experimental axiom: this file checks the worked numbers of the article exactly; the optical
properties of tissue (μ_s = 10 mm⁻¹) are typical textbook values, not a measurement checked here.

* `ballistic_fraction_1mm`: e^{-10} < 5 × 10⁻⁵ (fraction surviving 1 mm of tissue).
* `photon_rate_800nm`: 10 mW at 800 nm is between 4.02 × 10¹⁶ and 4.03 × 10¹⁶ photons/s
  (from the exact SI h and c).
* `four_mm_less_than_one`: after 4 mm (40 scattering lengths) fewer than one ballistic photon
  per second remains from that beam, because e^{40} > 4.03 × 10¹⁶.
* `transit_time`: 1 cm of tissue with n = 1.4 takes between 46.6 and 46.8 ps.
* `oct_resolution`: the OCT axial resolution (2 ln 2/π) λ²/Δλ for λ = 1310 nm and Δλ = 100 nm
  is between 7.5 and 7.7 μm (in air).
-/

namespace WikiPhysics.BallisticPhoton

theorem exp_ten_gt : (20000 : ℝ) < Real.exp 10 := by
  have e0 := Real.exp_one_gt_d9
  have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  have lo : (2.7182818283 : ℝ) ^ 10 < Real.exp 1 ^ 10 :=
    pow_lt_pow_left₀ e0 (by norm_num) (by norm_num)
  rw [h10]; have : (20000 : ℝ) < 2.7182818283 ^ 10 := by norm_num
  linarith

theorem ballistic_fraction_1mm : Real.exp (-10) < 5e-5 := by
  have h := exp_ten_gt
  have hp := Real.exp_pos 10
  rw [Real.exp_neg, inv_lt_comm₀ hp (by norm_num)]
  norm_num; linarith

theorem photon_rate_800nm : (4.02e16 : ℝ) < 0.01 * 800e-9 / (h * c) ∧
    0.01 * 800e-9 / (h * c) < (4.03e16 : ℝ) := by
  unfold h c; constructor <;> norm_num

theorem four_mm_less_than_one : (4.03e16 : ℝ) < Real.exp 40 := by
  have e0 := Real.exp_one_gt_d9
  have h40 : Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
  have lo : (2.7182818283 : ℝ) ^ 40 < Real.exp 1 ^ 40 :=
    pow_lt_pow_left₀ e0 (by norm_num) (by norm_num)
  rw [h40]; have : (4.03e16 : ℝ) < 2.7182818283 ^ 40 := by norm_num
  linarith

theorem transit_time : (46.6e-12 : ℝ) < 1.4 * 0.01 / c ∧ 1.4 * 0.01 / c < (46.8e-12 : ℝ) := by
  unfold c; constructor <;> norm_num

/-- (2 ln 2/π)·λ²/Δλ with λ = 1310 nm, Δλ = 100 nm, converted to μm (÷ 1000). -/
theorem oct_resolution :
    (7.5 : ℝ) < 2 * Real.log 2 * 1310 ^ 2 / (Real.pi * 100000) ∧
    2 * Real.log 2 * 1310 ^ 2 / (Real.pi * 100000) < (7.7 : ℝ) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end WikiPhysics.BallisticPhoton
