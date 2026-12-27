import Mathlib

/-!
# World line — קו עולם

Units c = 1.

* `interval_invariant`: t² − x² is unchanged by a Lorentz boost with γ²(1 − v²) = 1.
* `twins`: 5² − 3² = 4², so 8 years against 10.
* `reversed_triangle`: for two equal-duration legs with displacements ±d, 2√(T² − d²) ≤ 2T.
* `meeting`: x = 100t and x = 150(t − 1) meet at t = 3, x = 300.
* `four_velocity`: γ²(c² − v²) = c² when γ²(1 − v²/c²) = 1.
* `hyperbola_below_light`: on x² − t² = a² with a ≠ 0 one has |t| < |x|.
* `proper_time_gain`: the integral ∫₀ᵀ (g h − h'²/2) dt for h = g t(T − t)/2 is g²T³/24; its value for T = 2 s.

No experimental axiom: the statements are kinematic identities.
-/

namespace WikiPhysics.WorldLineBasics

noncomputable section

theorem interval_invariant (t x v γ : ℝ) (h : γ ^ 2 * (1 - v ^ 2) = 1) :
    (γ * (t - v * x)) ^ 2 - (γ * (x - v * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * h

theorem twins : (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 ∧ (4 : ℝ) + 4 = 8 ∧ (0.6 : ℝ) * 5 = 3 := by norm_num

theorem reversed_triangle (T d : ℝ) (hT : 0 ≤ T) : 2 * Real.sqrt (T ^ 2 - d ^ 2) ≤ 2 * T := by
  have h : Real.sqrt (T ^ 2 - d ^ 2) ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d])
  rw [Real.sqrt_sq hT] at h
  linarith

theorem meeting (t : ℝ) (h : 100 * t = 150 * (t - 1)) : t = 3 ∧ 100 * t = 300 := by
  have : t = 3 := by linarith
  exact ⟨this, by rw [this]; norm_num⟩

theorem four_velocity (c v γ : ℝ) (hc : c ≠ 0) (h : γ ^ 2 * (1 - v ^ 2 / c ^ 2) = 1) :
    γ ^ 2 * (c ^ 2 - v ^ 2) = c ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have e : c ^ 2 - v ^ 2 = c ^ 2 * (1 - v ^ 2 / c ^ 2) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hc2]
  rw [e]
  linear_combination c ^ 2 * h

theorem hyperbola_below_light (x t a : ℝ) (ha : a ≠ 0) (h : x ^ 2 - t ^ 2 = a ^ 2) : |t| < |x| := by
  apply sq_lt_sq.mp
  have : 0 < a ^ 2 := by positivity
  linarith

/-- gain of proper time (times c²) of a ball thrown up for a time T over a clock held in the hand -/
theorem proper_time_gain (g T : ℝ) :
    ∫ t in (0:ℝ)..T, (g ^ 2 * T / 2 * t - g ^ 2 / 2 * t ^ 2 - g ^ 2 / 2 * (T / 2 - t) ^ 2) = g ^ 2 * T ^ 3 / 24 := by
  have e : ∀ t : ℝ, g ^ 2 * T / 2 * t - g ^ 2 / 2 * t ^ 2 - g ^ 2 / 2 * (T / 2 - t) ^ 2
      = (g ^ 2 * T) * t - g ^ 2 * t ^ 2 - g ^ 2 * T ^ 2 / 8 := by intro t; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]
    push_cast
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem gain_value : (3.5e-16 : ℝ) < 9.81 ^ 2 * 2 ^ 3 / 24 / 299792458 ^ 2 ∧
    (9.81 : ℝ) ^ 2 * 2 ^ 3 / 24 / 299792458 ^ 2 < 3.6e-16 := by constructor <;> norm_num

end

end WikiPhysics.WorldLineBasics
