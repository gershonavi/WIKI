import Mathlib

/-!
# Absolute vs convective instability — linear Ginzburg–Landau model

`u_t + U u_x = μ u + D u_xx`. The impulse response is
`G = exp(μ t - (x - U t)²/(4 D t)) / √(4π D t)`. No experimental axiom; checked:
the growth rate along rays, its maximum, the absolute-instability threshold, and
the worked thresholds.
-/

namespace WikiPhysics.AbsoluteInstability

/-- Along the ray `x = V t` the exponent of G is `t · σ(V)` with
`σ(V) = μ - (V - U)²/(4D)`. -/
theorem ray_exponent (μ U D V t : ℝ) (hD : D ≠ 0) (ht : t ≠ 0) :
    μ * t - (V * t - U * t) ^ 2 / (4 * D * t) = t * (μ - (V - U) ^ 2 / (4 * D)) := by
  first | (field_simp; ring) | field_simp

/-- The fastest-growing ray moves with the flow (V = U) and grows at rate μ. -/
theorem max_rate (μ U D V : ℝ) (hD : 0 < D) : μ - (V - U) ^ 2 / (4 * D) ≤ μ := by
  have : 0 ≤ (V - U) ^ 2 / (4 * D) := by positivity
  linarith

/-- At a fixed point (V = 0) the rate is `μ - U²/(4D)`: absolute instability iff `μ > U²/(4D)`. -/
theorem fixed_point_rate (μ U D : ℝ) : μ - (0 - U) ^ 2 / (4 * D) = μ - U ^ 2 / (4 * D) := by ring

theorem absolute_iff (μ U D : ℝ) (hD : 0 < D) :
    0 < μ - U ^ 2 / (4 * D) ↔ U ^ 2 < 4 * D * μ := by
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Examples with U = D = 1: threshold μ = 1/4; μ = 1/10 convective, μ = 1/2 absolute. -/
theorem examples : (1:ℝ) ^ 2 / (4 * 1) = 1 / 4 ∧ (1 / 10 : ℝ) - 1 / 4 < 0 ∧ 0 < (1 / 2 : ℝ) - 1 / 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Edges of the wave packet (σ = 0) travel at `V = U ± 2√(μD)`. -/
theorem packet_edges (μ U D : ℝ) (hD : 0 < D) (hμ : 0 ≤ μ) :
    μ - ((U + 2 * Real.sqrt (μ * D)) - U) ^ 2 / (4 * D) = 0 := by
  have hs : Real.sqrt (μ * D) ^ 2 = μ * D := Real.sq_sqrt (by positivity)
  have e : ((U + 2 * Real.sqrt (μ * D)) - U) ^ 2 = 4 * (μ * D) := by
    rw [show (U + 2 * Real.sqrt (μ * D)) - U = 2 * Real.sqrt (μ * D) by ring, mul_pow, hs]; ring
  rw [e]
  first | (field_simp; ring) | field_simp

end WikiPhysics.AbsoluteInstability
