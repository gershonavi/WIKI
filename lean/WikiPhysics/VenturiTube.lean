import Mathlib

/-!
# Venturi tube

Theory: continuity v1 = β² v2 and Bernoulli p1 + ρv1²/2 = p2 + ρv2²/2 give
Δp = ρ v2² (1 - β⁴)/2, so v2 = √(2Δp/(ρ(1 - β⁴))) and Q = C A2 v2.

Worked example: D = 100 mm, d = 50 mm, Δp = 20 kPa, water, C = 0.995.

No experimental axiom: C = 0.995 is the standard (ISO 5167-4) design value used as input.
-/

namespace WikiPhysics.VenturiTube

noncomputable section

/-- Bernoulli + continuity -/
theorem pressure_drop (ρ v2 β p1 p2 : ℝ)
    (hB : p1 + ρ * (β ^ 2 * v2) ^ 2 / 2 = p2 + ρ * v2 ^ 2 / 2) :
    p1 - p2 = ρ * v2 ^ 2 * (1 - β ^ 4) / 2 := by
  linear_combination hB

/-- solving for the throat velocity: v2² = 2Δp/(ρ(1 - β⁴)) -/
theorem throat_velocity_sq (ρ v2 β dp : ℝ) (hρ : ρ ≠ 0) (hb : 1 - β ^ 4 ≠ 0)
    (h : dp = ρ * v2 ^ 2 * (1 - β ^ 4) / 2) : v2 ^ 2 = 2 * dp / (ρ * (1 - β ^ 4)) := by
  rw [h]; first | (field_simp; ring) | field_simp

theorem v2_sq_example : 42.7 < 2 * (20000 : ℝ) / (998 * (1 - 0.5 ^ 4)) ∧ 2 * (20000 : ℝ) / (998 * (1 - 0.5 ^ 4)) < 42.8 := by
  constructor <;> norm_num

theorem v2_example : 6.53 < Real.sqrt (2 * 20000 / (998 * (1 - 0.5 ^ 4))) ∧
    Real.sqrt (2 * 20000 / (998 * (1 - 0.5 ^ 4))) < 6.55 := by
  constructor
  · rw [show (6.53 : ℝ) = Real.sqrt (6.53 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (6.55 : ℝ) = Real.sqrt (6.55 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- Q = C A2 v2 between 12.7 and 12.9 L/s (π between 3.1415 and 3.1416) -/
theorem flow_example :
    0.0127 < 0.995 * (Real.pi * 0.025 ^ 2) * Real.sqrt (2 * 20000 / (998 * (1 - 0.5 ^ 4))) ∧
    0.995 * (Real.pi * 0.025 ^ 2) * Real.sqrt (2 * 20000 / (998 * (1 - 0.5 ^ 4))) < 0.0129 := by
  obtain ⟨s1, s2⟩ := v2_example
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  constructor <;> nlinarith [Real.pi_pos]

/-- approach factor at β = 0.5: 1/√0.9375 between 1.032 and 1.033 -/
theorem approach_factor : 1.032 < 1 / Real.sqrt 0.9375 ∧ 1 / Real.sqrt 0.9375 < 1.033 := by
  have s1 : (0.96824 : ℝ) < Real.sqrt 0.9375 := by
    rw [show (0.96824 : ℝ) = Real.sqrt (0.96824 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt 0.9375 < 0.9683 := by
    rw [show (0.9683 : ℝ) = Real.sqrt (0.9683 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs : 0 < Real.sqrt 0.9375 := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

end

end WikiPhysics.VenturiTube
