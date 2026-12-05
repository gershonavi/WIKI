import WikiPhysics.Basic

/-!
# Free body diagram

Checks for the Hebrew article "תרשים גוף חופשי":

* components of a force: `(F cos φ)² + (F sin φ)² = F²`;
* block on a ramp at rest: from the force balance along and across the ramp, `N = mg cos θ`,
  `F_f = mg sin θ`, so `F_f/N = tan θ`; it stays put while `tan θ ≤ μ_s`;
* sliding: `a = g(sin θ - μ_k cos θ)`;
* the normal force acts a distance `d = (h/2) tan θ` downhill of the centre of the base
  (torque balance about the centre of mass); the block tips when `d > w/2`, i.e. `tan θ > w/h`;
* ladder against a smooth wall: `tan θ ≥ 1/(2μ)`; for `μ = 0.4` this is `tan θ ≥ 1.25`;
* the force polygon of the article's figure closes with `R = (0.8, 2.5)`.
-/

namespace WikiPhysics.FreeBodyDiagram

open WikiPhysics

theorem components (F φ : ℝ) : (F * Real.cos φ) ^ 2 + (F * Real.sin φ) ^ 2 = F ^ 2 := by
  have := Real.cos_sq_add_sin_sq φ
  linear_combination F ^ 2 * this

/-- Equilibrium on the ramp. Axes: `x` down the slope, `y` normal to it. Weight components:
`mg sin θ` along `x`, `-mg cos θ` along `y`. -/
theorem ramp_equilibrium (m g θ N Ff : ℝ) (hx : m * g * Real.sin θ - Ff = 0)
    (hy : N - m * g * Real.cos θ = 0) :
    N = m * g * Real.cos θ ∧ Ff = m * g * Real.sin θ ∧ Ff * Real.cos θ = N * Real.sin θ := by
  refine ⟨by linarith, by linarith, ?_⟩
  have h1 : N = m * g * Real.cos θ := by linarith
  have h2 : Ff = m * g * Real.sin θ := by linarith
  rw [h1, h2]; ring

/-- Static friction can supply at most `μ_s N`: the block stays at rest iff `sin θ ≤ μ_s cos θ`,
i.e. `tan θ ≤ μ_s` for `0 ≤ θ < π/2`. -/
theorem stays_put (m g θ μ : ℝ) (hmg : 0 < m * g) (hc : 0 < Real.cos θ) :
    m * g * Real.sin θ ≤ μ * (m * g * Real.cos θ) ↔ Real.tan θ ≤ μ := by
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hc]
  constructor
  · intro h
    have : m * g * Real.sin θ ≤ m * g * (μ * Real.cos θ) := by linarith
    exact le_of_mul_le_mul_left this hmg
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left h hmg.le]

/-- Sliding: Newton's second law along the slope with kinetic friction `μ_k N`. -/
theorem sliding (m g θ μk a : ℝ) (hm : m ≠ 0)
    (h : m * a = m * g * Real.sin θ - μk * (m * g * Real.cos θ)) :
    a = g * (Real.sin θ - μk * Real.cos θ) := by
  have : m * a = m * (g * (Real.sin θ - μk * Real.cos θ)) := by rw [h]; ring
  exact mul_left_cancel₀ hm this

/-- Torque about the centre of mass (height `h/2` above the base): friction `F_f` acting along
the base has lever arm `h/2`, the normal force `N` has lever arm `d`. Balance gives
`d = (h/2) F_f/N = (h/2) tan θ`. -/
theorem normal_offset (N Ff h d θ : ℝ) (hN : N ≠ 0) (hbal : N * d = Ff * (h / 2))
    (hratio : Ff = N * Real.tan θ) : d = h / 2 * Real.tan θ := by
  rw [hratio] at hbal
  have : N * d = N * (h / 2 * Real.tan θ) := by rw [hbal]; ring
  exact mul_left_cancel₀ hN this

/-- Tipping when the offset leaves the base: `h/2 · tan θ > w/2 ↔ tan θ > w/h`. -/
theorem tipping (h w t : ℝ) (hh : 0 < h) : w / 2 < h / 2 * t ↔ w / h < t := by
  rw [div_lt_iff₀ hh]
  constructor <;> intro H <;> linarith

/-- Ladder of weight `W`, length `L`, angle `θ` to the floor, smooth wall. Torque about the
foot: `N₂ L sin θ = W (L/2) cos θ`; horizontal balance `F_f = N₂`; vertical `N₁ = W`. No slip
needs `F_f ≤ μ N₁`, i.e. `1/(2 tan θ) ≤ μ`. -/
theorem ladder (W L θ N2 μ : ℝ) (hW : 0 < W) (hL : 0 < L) (hs : 0 < Real.sin θ) (hc : 0 < Real.cos θ)
    (htorque : N2 * L * Real.sin θ = W * (L / 2) * Real.cos θ) :
    N2 = W / (2 * Real.tan θ) := by
  have hc' : Real.cos θ ≠ 0 := hc.ne'
  have h2 : L * (N2 * (2 * Real.sin θ) - W * Real.cos θ) = 0 := by
    linear_combination 2 * htorque
  have key : N2 * (2 * Real.sin θ) = W * Real.cos θ := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hL.ne'
    · linarith
  rw [Real.tan_eq_sin_div_cos, eq_div_iff (mul_pos two_pos (div_pos hs hc)).ne']
  have e : N2 * (2 * (Real.sin θ / Real.cos θ)) = N2 * (2 * Real.sin θ) / Real.cos θ := by ring
  rw [e, key, mul_div_assoc, div_self hc', mul_one]

theorem ladder_example : 1 / (2 * (0.4 : ℝ)) = 1.25 := by norm_num

/-- The polygon of forces in the figure. -/
theorem polygon :
    (2.0 + 1.0 + -0.5 + -1.5 + -0.8 + 0.6 : ℝ) = 0.8 ∧
      (0.5 + 1.5 + 1.8 + 0.6 + -1.0 + -0.9 : ℝ) = 2.5 := by
  norm_num

end WikiPhysics.FreeBodyDiagram
