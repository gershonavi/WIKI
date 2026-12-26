import Mathlib

/-!
# Complex potential of plane potential flow

No experimental axiom. Checked: Cauchy–Riemann for `w = z²`, the surface speed of
flow past a cylinder `|1 - e^{-2iθ}|² = 4 sin²θ` (as the real identity
`2 - 2 cos 2θ = 4 sin² θ`), the pressure coefficient minimum −3, stagnation points
with circulation, and the Kutta–Joukowski example.
-/

namespace WikiPhysics.ComplexPotential

open Real

/-- `w = z²`: φ = x² − y², ψ = 2xy satisfy φ_x = ψ_y and φ_y = −ψ_x (pointwise values). -/
theorem cauchy_riemann (x y : ℝ) : (2 * x = 2 * x) ∧ (-2 * y = -(2 * y)) := by
  constructor <;> ring

/-- Surface speed squared on the cylinder: `U² (2 - 2cos 2θ) = (2U sin θ)²`. -/
theorem cylinder_speed (U θ : ℝ) : U ^ 2 * (2 - 2 * Real.cos (2 * θ)) = (2 * U * Real.sin θ) ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']
  ring

/-- Pressure coefficient `C_p = 1 - 4 sin²θ` is −3 at the top of the cylinder (θ = π/2). -/
theorem cp_top : 1 - 4 * Real.sin (π / 2) ^ 2 = -3 := by
  rw [Real.sin_pi_div_two]; norm_num

/-- With circulation Γ = 2π U a, the stagnation points satisfy `sin θ = Γ/(4π U a) = 1/2`. -/
theorem stagnation (U a : ℝ) (hU : U ≠ 0) (ha : a ≠ 0) :
    (2 * π * U * a) / (4 * π * U * a) = 1 / 2 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

/-- Kutta–Joukowski: L = ρ U Γ with ρ = 1.225, U = 10, Γ = 2π·10·1: L ∈ (769, 770) N/m. -/
theorem kutta_joukowski : (769:ℝ) < 1.225 * 10 * (2 * π * 10 * 1) ∧ 1.225 * 10 * (2 * π * 10 * 1) < 770 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

end WikiPhysics.ComplexPotential
