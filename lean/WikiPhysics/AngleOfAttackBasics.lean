import Mathlib

/-!
# Angle of attack — זווית התקפה

* `lumped_vortex`: Γ/(2π(c/2)) = V s (s = sin α) and lift ρVΓ per unit span give C_L = 2π s.
* `finite_wing`: C = a₀(α − C/k) gives C = a₀ α/(1 + a₀/k), k = πeA; `light_aircraft`: 4.6–4.7 per radian.
* `best_glide`: C_D0/C + C/k ≥ 2√(C_D0/k), written without the root: (C_D0/C + C/k)² ≥ 4 C_D0/k. `glide_number`.
* `level_flight`, `stall_speed`, `turn`, `newton`: worked numbers.
No experimental axiom: no measured lift slope with a published error bar was found; the stall angles quoted are ranges.
-/

namespace WikiPhysics.AngleOfAttackBasics

noncomputable section

theorem lumped_vortex (rho V c s G : ℝ) (hr : rho ≠ 0) (hV : V ≠ 0) (hc : c ≠ 0) (h : G / (2 * Real.pi * (c / 2)) = V * s) :
    rho * V * G / (1 / 2 * rho * V ^ 2 * c) = 2 * Real.pi * s := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : 2 * Real.pi * (c / 2) ≠ 0 := by positivity
  have hG : G = V * s * (2 * Real.pi * (c / 2)) := (div_eq_iff hd).mp h
  rw [hG]
  first | (field_simp; done) | (field_simp; ring)

theorem finite_wing (a0 k al C : ℝ) (hk : 0 < k) (ha : 0 < a0) (h : C = a0 * (al - C / k)) : C = a0 * al / (1 + a0 / k) := by
  have h1 : 0 < 1 + a0 / k := by positivity
  rw [eq_div_iff (ne_of_gt h1)]
  have e : C * (1 + a0 / k) = C + a0 * (C / k) := by ring
  rw [e]
  linarith

theorem light_aircraft : 4.6 < 2 * Real.pi / (1 + 2 / (0.8 * 7.3)) ∧ 2 * Real.pi / (1 + 2 / (0.8 * 7.3)) < 4.7 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

theorem best_glide (d k C : ℝ) (hC : 0 < C) (hk : 0 < k) : 4 * (d / k) ≤ (d / C + C / k) ^ 2 := by
  have e : (d / C + C / k) ^ 2 - 4 * (d / k) = (d / C - C / k) ^ 2 := by
    have h1 := ne_of_gt hC
    have h2 := ne_of_gt hk
    field_simp
    ring
  linarith [sq_nonneg (d / C - C / k)]

theorem glide_number : (0.74 : ℝ) ^ 2 < 18.35 * 0.03 ∧ (18.35 : ℝ) * 0.03 < 0.75 ^ 2 ∧ (12 : ℝ) < 0.74 / 0.06 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem level_flight : (0.299 : ℝ) < 10700 / (0.5 * 1.225 * 60 ^ 2 * 16.2) ∧ (10700 : ℝ) / (0.5 * 1.225 * 60 ^ 2 * 16.2) < 0.300 ∧ (60 / 40 : ℝ) ^ 2 = 2.25 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem stall_speed : (25.9 : ℝ) ^ 2 < 2 * 10700 / (1.225 * 16.2 * 1.6) ∧ (2 : ℝ) * 10700 / (1.225 * 16.2 * 1.6) < 26 ^ 2 := by constructor <;> norm_num

/-- at 60° bank cos φ = 1/2: twice the lift, twice the squared stall speed -/
theorem turn : (36.6 : ℝ) ^ 2 < 2 * (2 * 10700 / (1.225 * 16.2 * 1.6)) ∧ (2 : ℝ) * (2 * 10700 / (1.225 * 16.2 * 1.6)) < 36.8 ^ 2 := by constructor <;> norm_num

/-- the ratio of 2π s to Newton's 2 s² is π/s; for s = 0.0872 (5°) it is about 36 -/
theorem newton (s : ℝ) (hs : s ≠ 0) : 2 * Real.pi * s / (2 * s ^ 2) = Real.pi / s := by
  first | (field_simp; done) | (field_simp; ring)

theorem newton_five : 36 < Real.pi / 0.0872 ∧ Real.pi / 0.0872 < 36.1 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [Real.pi_gt_d4]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [Real.pi_lt_d4]

end

end WikiPhysics.AngleOfAttackBasics
