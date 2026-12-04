import WikiPhysics.Basic

/-!
# העתק זוויתי (Angular displacement)

* Arc length `s = r θ`; a full turn is `2π` rad.
* Finite rotations do not commute: rotating by 90° about x then y differs from y then x.
* The generators of infinitesimal rotations obey `[L_x, L_y] = L_z`, and an infinitesimal
  rotation `I + dθ A` with skew-symmetric `A` preserves lengths to first order.
-/

namespace WikiPhysics.AngularDisplacement
open WikiPhysics Matrix

/-- A full turn: `θ = 2π r / r = 2π`. -/
theorem full_turn (r : ℝ) (hr : r ≠ 0) : 2 * Real.pi * r / r = 2 * Real.pi := by
  rw [mul_div_assoc, div_self hr, mul_one]

/-- Degrees to radians: 60° = π/3, 210° = 7π/6, 210° − 60° = 150° = 5π/6. -/
theorem example_angles : (60 : ℝ) / 360 * (2 * Real.pi) = Real.pi / 3 ∧
    (210 - 60 : ℝ) / 360 * (2 * Real.pi) = 5 * Real.pi / 6 := by
  constructor <;> ring

/-- Rotation by 90° about x (integer matrix). -/
def Rx : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
/-- Rotation by 90° about y. -/
def Ry : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 1, 0; -1, 0, 0]

/-- The two orders give different results (entry (0,1) is 1 in one order and 0 in the other). -/
theorem rotations_do_not_commute : Ry * Rx ≠ Rx * Ry := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Rx, Ry, Matrix.mul_apply, Fin.sum_univ_three] at this

/-- Generators of rotations about x, y, z. -/
def Lx : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def Ly : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def Lz : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- The commutator of two infinitesimal rotations is a rotation about the third axis. -/
theorem commutator : Lx * Ly - Ly * Lx = Lz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_three]

/-- `L_x` is skew-symmetric. -/
theorem Lx_skew : Lxᵀ = -Lx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Lx]

/-- An infinitesimal rotation about x, `v ↦ v + dθ L_x v`, changes `|v|²` only at second order:
`v · (L_x v) = 0`. -/
theorem length_first_order (v₁ v₂ v₃ dθ : ℝ) :
    (v₁) ^ 2 + (v₂ - dθ * v₃) ^ 2 + (v₃ + dθ * v₂) ^ 2 =
      v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + dθ ^ 2 * (v₂ ^ 2 + v₃ ^ 2) := by
  ring

/-- Arc length of 1 rad on a circle of radius r is r; one revolution `N = θ/(2π)`. -/
theorem revolutions (θ : ℝ) : θ / (2 * Real.pi) * (2 * Real.pi) = θ :=
  div_mul_cancel₀ θ (by positivity)

end WikiPhysics.AngularDisplacement
