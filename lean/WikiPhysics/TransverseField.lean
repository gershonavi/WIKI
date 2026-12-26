import Mathlib

/-!
# Transverse and longitudinal parts of a vector field (Fourier space)

No experimental axiom. With `k = (k₁,k₂,k₃) ≠ 0` and `F = (F₁,F₂,F₃)`, the transverse
part is `F⊥ = F - (k·F / k·k) k`. Checked: `k · F⊥ = 0`, the projector is idempotent,
its trace is 2 (two polarizations), and the worked example.
-/

namespace WikiPhysics.TransverseField

def dot (a1 a2 a3 b1 b2 b3 : ℝ) : ℝ := a1 * b1 + a2 * b2 + a3 * b3

/-- Longitudinal coefficient `k·F / k·k`. -/
noncomputable def coef (k1 k2 k3 F1 F2 F3 : ℝ) : ℝ :=
  dot k1 k2 k3 F1 F2 F3 / dot k1 k2 k3 k1 k2 k3

/-- The transverse part is orthogonal to k. -/
theorem transverse_orth (k1 k2 k3 F1 F2 F3 : ℝ) (hk : dot k1 k2 k3 k1 k2 k3 ≠ 0) :
    dot k1 k2 k3 (F1 - coef k1 k2 k3 F1 F2 F3 * k1) (F2 - coef k1 k2 k3 F1 F2 F3 * k2)
      (F3 - coef k1 k2 k3 F1 F2 F3 * k3) = 0 := by
  have hs : coef k1 k2 k3 F1 F2 F3 * dot k1 k2 k3 k1 k2 k3 = dot k1 k2 k3 F1 F2 F3 := by
    unfold coef; field_simp
  unfold dot at hs ⊢
  linear_combination -hs

/-- Projecting twice changes nothing: the longitudinal coefficient of `F⊥` is zero. -/
theorem idempotent (k1 k2 k3 F1 F2 F3 : ℝ) (hk : dot k1 k2 k3 k1 k2 k3 ≠ 0) :
    dot k1 k2 k3 (F1 - coef k1 k2 k3 F1 F2 F3 * k1) (F2 - coef k1 k2 k3 F1 F2 F3 * k2)
      (F3 - coef k1 k2 k3 F1 F2 F3 * k3) / dot k1 k2 k3 k1 k2 k3 = 0 := by
  rw [transverse_orth k1 k2 k3 F1 F2 F3 hk, zero_div]

/-- Trace of the transverse projector `δᵢⱼ - kᵢkⱼ/k²` is 2. -/
theorem trace_two (k1 k2 k3 : ℝ) (hk : k1 ^ 2 + k2 ^ 2 + k3 ^ 2 ≠ 0) :
    (1 - k1 ^ 2 / (k1 ^ 2 + k2 ^ 2 + k3 ^ 2)) + (1 - k2 ^ 2 / (k1 ^ 2 + k2 ^ 2 + k3 ^ 2))
      + (1 - k3 ^ 2 / (k1 ^ 2 + k2 ^ 2 + k3 ^ 2)) = 2 := by
  first | (field_simp; ring) | field_simp

/-- Example: k = (1,1,0), F = (1,0,0): F∥ = (1/2,1/2,0), F⊥ = (1/2,-1/2,0). -/
theorem example_split :
    dot 1 1 0 1 0 0 / dot 1 1 0 1 1 0 = 1/2 ∧
    ((1:ℝ) - 1/2 * 1, (0:ℝ) - 1/2 * 1, (0:ℝ) - 1/2 * 0) = (1/2, -1/2, 0) := by
  unfold dot
  constructor
  · norm_num
  · norm_num

end WikiPhysics.TransverseField
