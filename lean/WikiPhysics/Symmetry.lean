import WikiPhysics.Basic

/-!
# סימטריה (פיזיקה) (Symmetry in physics)
-/

namespace WikiPhysics.Symmetry

/-- Kinetic energy of two equal masses is unchanged when the velocities are swapped. -/
theorem swap_symmetry (m v₁ v₂ : ℝ) :
    m / 2 * (v₁ ^ 2 + v₂ ^ 2) = m / 2 * (v₂ ^ 2 + v₁ ^ 2) := by ring

/-- Parity = reflection in all three coordinate planes: composing the three reflections
gives r ↦ −r. -/
def reflX (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-r.1, r.2.1, r.2.2)
def reflY (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (r.1, -r.2.1, r.2.2)
def reflZ (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (r.1, r.2.1, -r.2.2)

theorem parity_is_three_reflections (r : ℝ × ℝ × ℝ) :
    reflX (reflY (reflZ r)) = -r := by
  obtain ⟨x, y, z⟩ := r
  ext <;> simp [reflX, reflY, reflZ]

/-- A single mirror reflection has determinant −1, parity in 3D has determinant (−1)³ = −1,
and in 2D a point reflection is a rotation by 180° (determinant (−1)² = +1). -/
theorem parity_det : (-1 : ℤ) ^ 3 = -1 ∧ (-1 : ℤ) ^ 2 = 1 := by norm_num

/-- Time translation symmetry: for x(t) = x₀ + v t (free motion) the energy ½ m v² is the
same at every time — the derivative of the position is the constant `v`. -/
theorem free_motion_constant_velocity (x₀ v : ℝ) (t : ℝ) :
    deriv (fun s => x₀ + v * s) t = v := by
  have := ((hasDerivAt_id t).const_mul v).const_add x₀
  simpa using this.deriv

/-- U(1): phases are angles modulo 360°; 5° and 365° are the same phase. -/
theorem phase_mod : (365 : ℤ) % 360 = 5 := by norm_num

end WikiPhysics.Symmetry
