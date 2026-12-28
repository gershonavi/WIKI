import WikiPhysics.Basic

/-!
# Aeronautics — אווירונאוטיקה

* No experimental axiom: the aircraft data are rounded typical numbers, taken as given.
* `balloon`: lift per cubic metre of air at 373 K in air at 288 K, and 2800 m³. `stall`: v² = 2mg/(ρSC_L).
* `glide_min`: C₀/x + kx ≥ 2 s whenever s² = C₀k (AM–GM). `glide_example`: 1/(2√(C₀k)) between 11.39 and 11.40.
* `human`, `scaling` (2.6⁶ < 315 < 2.61⁶), `breguet_factor`, `sound`, `mach_angle`: worked numbers.
* The logarithm in Breguet's formula was evaluated numerically only.
-/

namespace WikiPhysics.AeronauticsBasics

noncomputable section

theorem balloon : (0.278 : ℝ) < 1.225 * (1 - 288 / 373) ∧ 1.225 * (1 - 288 / 373) < (0.28 : ℝ) ∧
    (780 : ℝ) < 2800 * (1.225 * (1 - 288 / 373)) ∧ 2800 * (1.225 * (1 - 288 / 373)) < (783 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem stall : (27 : ℝ) ^ 2 < 2 * 1111 * 9.81 / (1.225 * 16.2 * 1.5) ∧
    2 * 1111 * 9.81 / (1.225 * 16.2 * 1.5) < (27.1 : ℝ) ^ 2 := by constructor <;> norm_num

theorem glide_min (C0 k x s : ℝ) (hx : 0 < x) (hs : s ^ 2 = C0 * k) (hk : 0 < k) : 2 * s ≤ C0 / x + k * x := by
  have h1 : C0 / x + k * x - 2 * s = (k * x - s) ^ 2 / (k * x) := by
    have hC : C0 = s ^ 2 / k := by rw [hs, mul_div_assoc, div_self hk.ne', mul_one]
    have hx' := hx.ne'
    have hk' := hk.ne'
    rw [hC]
    field_simp
    ring
  have h2 : 0 ≤ (k * x - s) ^ 2 / (k * x) := by positivity
  linarith

theorem glide_example : 4 * (0.035 * 0.055) * (11.39 : ℝ) ^ 2 < 1 ∧ (1 : ℝ) < 4 * (0.035 * 0.055) * (11.4 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem best_speed : (37 : ℝ) ^ 2 < 2 * 1111 * 9.81 / (1.225 * 16.2 * 0.798) ∧
    2 * 1111 * 9.81 / (1.225 * 16.2 * 0.798) < (37.2 : ℝ) ^ 2 := by constructor <;> norm_num

theorem human : (261 : ℝ) < 100 * 9.81 / 30 * 8 ∧ 100 * 9.81 / 30 * 8 < (262 : ℝ) := by constructor <;> norm_num

theorem scaling : (2.6 : ℝ) ^ 6 < 350000 / 1111 ∧ (350000 / 1111 : ℝ) < 2.61 ^ 6 := by constructor <;> norm_num

theorem breguet_factor : (1.534e6 : ℝ) < 0.35 * 43e6 / 9.81 ∧ 0.35 * 43e6 / 9.81 < (1.535e6 : ℝ) := by
  constructor <;> norm_num

theorem sound : (295 : ℝ) ^ 2 < 1.4 * 287.05 * 216.65 ∧ 1.4 * 287.05 * 216.65 < (295.1 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem mach_angle : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six

end

end WikiPhysics.AeronauticsBasics
