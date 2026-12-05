import WikiPhysics.Basic

/-!
# Linear motion

Checks for the Hebrew article "תנועה קווית":

* constant acceleration: `x(t) = x₀ + v₀t + at²/2` has derivative `v₀ + at`, and that has derivative `a`;
* the derived relations `v² = v₀² + 2a(x − x₀)` and `x − x₀ = t(v₀ + v)/2`;
* displacement never exceeds distance travelled: `|x₂ − x₀| ≤ |x₁ − x₀| + |x₂ − x₁|`, and a round trip
  has zero displacement but positive distance;
* the example of the figure: 2 m/s² for 5 s, 7 s at 10 m/s, then −2 m/s² for 5 s gives 120 m;
* stopping a car from 90 km/h with 1 s reaction and 7 m/s² braking: 69–70 m;
* rotational analogue: `Σ ½ mⱼ(rⱼω)² = ½ (Σ mⱼrⱼ²) ω²`.
-/

namespace WikiPhysics.LinearMotion

theorem position_deriv (x0 v0 a t : ℝ) :
    HasDerivAt (fun t => x0 + v0 * t + a * t ^ 2 / 2) (v0 + a * t) t := by
  have := ((hasDerivAt_id' t).const_mul v0).const_add x0 |>.add
    (((hasDerivAt_pow 2 t).const_mul a).div_const 2)
  refine this.congr_deriv ?_
  push_cast; ring

theorem velocity_deriv (v0 a t : ℝ) : HasDerivAt (fun t => v0 + a * t) a t := by
  have := ((hasDerivAt_id' t).const_mul a).const_add v0
  refine this.congr_deriv ?_
  ring

theorem timeless (x0 v0 a t : ℝ) :
    (v0 + a * t) ^ 2 = v0 ^ 2 + 2 * a * ((x0 + v0 * t + a * t ^ 2 / 2) - x0) := by ring

theorem mean_speed (x0 v0 a t : ℝ) :
    (x0 + v0 * t + a * t ^ 2 / 2) - x0 = t * (v0 + (v0 + a * t)) / 2 := by ring

theorem displacement_le_distance (x0 x1 x2 : ℝ) : |x2 - x0| ≤ |x1 - x0| + |x2 - x1| := by
  have := abs_sub_le x2 x1 x0
  linarith [abs_sub_comm x1 x0, abs_sub_comm x2 x1]

theorem round_trip (d : ℝ) (hd : 0 < d) : |(0 : ℝ) - 0| = 0 ∧ 0 < |d - 0| + |0 - d| := by
  constructor
  · simp
  · have : 0 < |d - 0| := by simp [hd.ne']
    linarith [abs_nonneg (0 - d)]

theorem figure_example :
    (2 * 5 ^ 2 / 2 : ℝ) + 10 * 7 + (10 * 5 - 2 * 5 ^ 2 / 2) = 120 := by norm_num

theorem stopping_90 :
    69 < (90 / 3.6 : ℝ) * 1 + (90 / 3.6) ^ 2 / (2 * 7) ∧ (90 / 3.6 : ℝ) * 1 + (90 / 3.6) ^ 2 / (2 * 7) < 70 := by
  constructor <;> norm_num

theorem rotational_ke {n : ℕ} (m r : Fin n → ℝ) (ω : ℝ) :
    ∑ j, m j * (r j * ω) ^ 2 / 2 = (∑ j, m j * r j ^ 2) * ω ^ 2 / 2 := by
  rw [Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

end WikiPhysics.LinearMotion
