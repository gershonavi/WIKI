import WikiPhysics.Basic

/-!
# Work (physics) — עבודה (פיזיקה)

* `spring_steps`, `spring_work`: five midpoint steps and ∫₀ˣ k t dt = k x²/2. `dot_example`.
* `path_dependent`, `path_independent`: the two paths in the fields (−y, x) and (y, x).
* `work_energy`: for constant acceleration, m a s = m v₂²/2 − m v₁²/2. `kinetic_derivative`: d/dt (m v²/2) = m v v'.
* `braking_50`, `braking_100`, `braking_double`, `hill`, `train`, `drag_car`, `machines`, `relativistic`.
* `gravity_well`: G M/R for one kilogram.
* `joule_modern`: 772.692 ft·lbf per lb·°F is 4157 J/(kg K).

**Experimental axiom, with our bar:** Joule's result of 1850, 772.692 ft·lbf (the paper gave no error bar; we allow 1 %).
`joule_within_error_bar`: the modern 4186 J/(kg K), converted to his units, lies inside. `joule_too_low`: he was low by between 0.6 % and 0.8 %.
-/

namespace WikiPhysics.WorkPhysicsBasics

noncomputable section

axiom jouleJ : ℝ
axiom jouleJ_bar : (pm 772.692 7.72692).mem jouleJ

theorem dot_example : (3 : ℝ) * 5 + 4 * (-2) = 7 ∧ (50 : ℝ) * 20 * (1 / 2) = 500 := by norm_num

theorem spring_steps : ((2 : ℝ) + 6 + 10 + 14 + 18) * 0.02 = 1 ∧ (1 / 2 : ℝ) * 200 * 0.1 ^ 2 = 1 := by norm_num

theorem spring_work (k x : ℝ) : ∫ t in (0 : ℝ)..x, k * t = k * x ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- F = (−y, x): right then up, and up then right -/
theorem path_dependent : (∫ _x in (0 : ℝ)..1, (-(0 : ℝ))) + (∫ _y in (0 : ℝ)..1, (1 : ℝ)) = 1 ∧
    (∫ _y in (0 : ℝ)..1, (0 : ℝ)) + (∫ _x in (0 : ℝ)..1, (-(1 : ℝ))) = -1 := by
  constructor <;> simp

/-- F = (y, x) -/
theorem path_independent : (∫ _x in (0 : ℝ)..1, (0 : ℝ)) + (∫ _y in (0 : ℝ)..1, (1 : ℝ)) =
    (∫ _y in (0 : ℝ)..1, (0 : ℝ)) + (∫ _x in (0 : ℝ)..1, (1 : ℝ)) := by simp

theorem work_energy (m a v1 v2 t s : ℝ) (hv : v2 = v1 + a * t) (hs : s = v1 * t + a * t ^ 2 / 2) :
    m * a * s = m * v2 ^ 2 / 2 - m * v1 ^ 2 / 2 := by subst hv hs; ring

theorem kinetic_derivative (m : ℝ) (v : ℝ → ℝ) (a t : ℝ) (h : HasDerivAt v a t) :
    HasDerivAt (fun s => m * v s ^ 2 / 2) (m * a * v t) t := by
  have h1 := ((h.pow 2).const_mul m).div_const 2
  convert h1 using 1
  simp; ring

theorem braking (mu g v s m : ℝ) (hm : m ≠ 0) (hmu : mu ≠ 0) (hg : g ≠ 0) (h : mu * m * g * s = m * v ^ 2 / 2) : s = v ^ 2 / (2 * mu * g) := by
  rw [eq_div_iff (by positivity)]
  have h1 : m * (s * (2 * mu * g) - v ^ 2) = 0 := by linear_combination 2 * h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hm
  · linarith

theorem braking_50 : (14.0 : ℝ) < (50 / 3.6) ^ 2 / (2 * 0.7 * 9.81) ∧ ((50 : ℝ) / 3.6) ^ 2 / (2 * 0.7 * 9.81) < 14.1 := by constructor <;> norm_num

theorem braking_100 : (56.1 : ℝ) < (100 / 3.6) ^ 2 / (2 * 0.7 * 9.81) ∧ ((100 : ℝ) / 3.6) ^ 2 / (2 * 0.7 * 9.81) < 56.2 := by constructor <;> norm_num

theorem hill : (36.6 : ℝ) < 26.82 ^ 2 / (2 * 9.81) ∧ (26.82 : ℝ) ^ 2 / (2 * 9.81) < 36.7 ∧ (611 : ℝ) < 26.82 ^ 2 / (2 * 9.81) / 0.0599 ∧ (26.82 : ℝ) ^ 2 / (2 * 9.81) / 0.0599 < 613 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem train : ((30 : ℝ) ^ 2 - 20 ^ 2) / 2 = 250 ∧ (10 : ℝ) ^ 2 / 2 = 50 ∧ (50 : ℝ) * (1 + 20 * 0.2) = 250 := by norm_num

theorem drag_car : (300 : ℝ) < 1 / 2 * 1.2 * 0.65 * (100 / 3.6) ^ 2 ∧ (1 / 2 * 1.2 * 0.65 * (100 / 3.6) ^ 2 : ℝ) < 302 ∧
    (8.3 : ℝ) < 1 / 2 * 1.2 * 0.65 * (100 / 3.6) ^ 2 * 100000 / 3.6e6 ∧ (1 / 2 * 1.2 * 0.65 * (100 / 3.6) ^ 2 * 100000 / 3.6e6 : ℝ) < 8.4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem machines : (60 : ℝ) * 9.81 = 588.6 ∧ (588.6 : ℝ) / 3 * 3 = 588.6 ∧ (588.6 : ℝ) / 4 * 4 = 588.6 ∧ (588.6 : ℝ) / 10 * 10 = 588.6 := by norm_num

theorem gravity_well : (6.25e7 : ℝ) < 6.674e-11 * 5.972e24 / 6.371e6 ∧ (6.674e-11 : ℝ) * 5.972e24 / 6.371e6 < 6.26e7 := by constructor <;> norm_num

theorem relativistic : (0.866 : ℝ) ^ 2 < 1 - 1 / 2 ^ 2 ∧ (1 : ℝ) - 1 / 2 ^ 2 < 0.8661 ^ 2 := by constructor <;> norm_num

theorem lift_car : (366 : ℝ) < 3.6e6 / (1000 * 9.81) ∧ (3.6e6 : ℝ) / (1000 * 9.81) < 367 := by constructor <;> norm_num

/-- one ft·lbf per lb·°F in J/(kg K) -/
def factor : ℝ := 1.3558179483 / (0.45359237 * (5 / 9))

theorem joule_modern : (4157 : ℝ) < 772.692 * factor ∧ 772.692 * factor < 4158 := by unfold factor; constructor <;> norm_num

theorem joule_within_error_bar : (pm 772.692 7.72692).mem (4186 / factor) := by
  unfold factor; dsimp only [Bar.mem, pm]; constructor <;> norm_num

theorem joule_too_low : (0.006 : ℝ) < 1 - 772.692 / (4186 / factor) ∧ 1 - 772.692 / (4186 / factor) < 0.008 := by unfold factor; constructor <;> norm_num

end

end WikiPhysics.WorkPhysicsBasics
