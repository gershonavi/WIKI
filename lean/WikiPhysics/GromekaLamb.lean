import Mathlib

/-!
# Gromeka–Lamb form of the momentum equation

`∂v/∂t + ∇(v²/2) − v × ω = −∇p/ρ + f`. No experimental axiom. Checked: the
identity `(v·∇)v = ∇(v²/2) − v×ω` in two dimensions (componentwise, with the partial
derivatives as symbols), `v · (v × ω) = 0` (Bernoulli along streamlines), solid-body
rotation (centripetal acceleration −Ω² r), and the rotating-bucket free surface.
-/

namespace WikiPhysics.GromekaLamb

/-- 2D, `v = (u, w)`, `ω = w_x − u_y`: x-component `u u_x + w u_y = (u u_x + w w_x) − w ω`. -/
theorem lamb_x (u w ux uy wx wy : ℝ) : u * ux + w * uy = (u * ux + w * wx) - w * (wx - uy) := by ring

/-- y-component `u w_x + w w_y = (u u_y + w w_y) + u ω`. -/
theorem lamb_y (u w ux uy wx wy : ℝ) : u * wx + w * wy = (u * uy + w * wy) + u * (wx - uy) := by ring

/-- `v · (v × ω) = 0` (3D, componentwise). -/
theorem lamb_perp (v1 v2 v3 o1 o2 o3 : ℝ) :
    v1 * (v2 * o3 - v3 * o2) + v2 * (v3 * o1 - v1 * o3) + v3 * (v1 * o2 - v2 * o1) = 0 := by ring

/-- Solid-body rotation: `∇(v²/2) = Ω² r`, `v × ω = 2Ω² r` ⇒ `(v·∇)v = −Ω² r` (centripetal). -/
theorem solid_body (Ω r : ℝ) : Ω ^ 2 * r - 2 * Ω ^ 2 * r = -(Ω ^ 2 * r) := by ring

/-- Rotating bucket: free-surface rise `Ω² r² / (2g)` with Ω = 10 s⁻¹, r = 0.1 m:
∈ (0.0509, 0.0510) m. -/
theorem bucket : (0.0509:ℝ) < 10 ^ 2 * 0.1 ^ 2 / (2 * 9.81) ∧ (10:ℝ) ^ 2 * 0.1 ^ 2 / (2 * 9.81) < 0.0510 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.GromekaLamb
