import WikiPhysics.Basic

/-!
# Bivectors — exterior product, magnitudes and rotors

In components the exterior product of two vectors is a bivector; in 2D
a ∧ b = (a₁b₂ − a₂b₁) e₁₂, in 3D its components are those of the cross product. The identity
(a·b)² − (a∧b)² = a²b², with (a∧b)² = −|a∧b|², is Lagrange's identity.

* No experimental axiom: this article is mathematics. The theorems check the identities and the
  worked examples.
* `lagrange2`, `lagrange3`: (a·b)² + |a∧b|² = |a|²|b|² in two and three dimensions.
* `example2d`: a = (3, 1), b = (1, 2): a·b = 5, a∧b = 5 e₁₂, and 5² + 5² = 10 · 5.
* `example3d`: a = (1, 2, 3), b = (4, 5, 6): a∧b = −3 e₂₃ + 6 e₃₁ − 3 e₁₂, a·b = 32, and
  32² + 54 = 14 · 77.
* `rotor_double_angle`: the sandwich R e₁ R⁻¹ with R = cos(θ/2) − e₁₂ sin(θ/2) gives the components
  (c² − s², 2cs) with c = cos(θ/2), s = sin(θ/2), which equal (cos θ, sin θ).
* `dimensions`: in 4D there are 4·3/2 = 6 basis bivectors and the even subalgebra has 2³ = 8
  dimensions; in 3D, 3 and 4.
* `projective_line`: the points (1, 0, 1) and (0, 1, 1) of RP² span the bivector with components
  (−1, −1, 1) on (e₂₃, e₃₁, e₁₂), the line x + y = z (z = 1: x + y = 1), and both points lie on it.
-/

namespace WikiPhysics.Bivector

theorem lagrange2 (a1 a2 b1 b2 : ℝ) :
    (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
  ring

theorem lagrange3 (a1 a2 a3 b1 b2 b3 : ℝ) :
    (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 +
      ((a2 * b3 - a3 * b2) ^ 2 + (a3 * b1 - a1 * b3) ^ 2 + (a1 * b2 - a2 * b1) ^ 2) =
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  ring

theorem example2d :
    (3 : ℝ) * 1 + 1 * 2 = 5 ∧ (3 : ℝ) * 2 - 1 * 1 = 5 ∧ (5 : ℝ) ^ 2 + 5 ^ 2 = (3 ^ 2 + 1 ^ 2) * (1 ^ 2 + 2 ^ 2) := by
  norm_num

theorem example3d :
    (2 : ℝ) * 6 - 3 * 5 = -3 ∧ (3 : ℝ) * 4 - 1 * 6 = 6 ∧ (1 : ℝ) * 5 - 2 * 4 = -3 ∧
    (1 : ℝ) * 4 + 2 * 5 + 3 * 6 = 32 ∧ (32 : ℝ) ^ 2 + ((-3) ^ 2 + 6 ^ 2 + (-3) ^ 2) = 14 * 77 := by
  norm_num

theorem rotor_double_angle (θ : ℝ) :
    Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ ∧
    2 * Real.cos (θ / 2) * Real.sin (θ / 2) = Real.sin θ := by
  have h : θ = 2 * (θ / 2) := by ring
  constructor
  · conv_rhs => rw [h]
    rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq (θ / 2)]; ring
  · conv_rhs => rw [h]
    rw [Real.sin_two_mul]; ring

theorem dimensions : 4 * 3 / 2 = 6 ∧ 2 ^ (4 - 1) = 8 ∧ 3 * 2 / 2 = 3 ∧ 2 ^ (3 - 1) = 4 := by
  decide

theorem projective_line :
    ((0 : ℝ) * 1 - 1 * 1 = -1 ∧ (1 : ℝ) * 0 - 1 * 1 = -1 ∧ (1 : ℝ) * 1 - 0 * 0 = 1) ∧
    ((-1 : ℝ) * 1 + -1 * 0 + 1 * 1 = 0 ∧ (-1 : ℝ) * 0 + -1 * 1 + 1 * 1 = 0) := by
  norm_num

end WikiPhysics.Bivector
