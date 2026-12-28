import Mathlib

/-!
# Unit vector — וקטור יחידה

* `normalised`: ‖v‖ = 1 after division by ‖v‖, in any real normed space.
* `projection_orthogonal`: v − ⟨v,u⟩u is orthogonal to a unit vector u.
* `derivative_orthogonal`: a differentiable curve with constant norm 1 (components x, y, z) has derivative orthogonal to it.
* `polar_r`, `polar_phi`: d r̂/dφ = φ̂ and d φ̂/dφ = −r̂, component by component.
* `polar_acceleration_x`: the x component of the acceleration formula, by algebra with c = cos φ, s = sin φ.
* `spherical_unit`, `spherical_orthogonal`; `quaternion_square`: the square of a pure unit quaternion is −1.
* numbers of the worked examples.

Pure mathematics; no experimental axiom. **Not checked:** Frenet formulas, the random-direction recipe, the flight distance.
-/

namespace WikiPhysics.UnitVector

noncomputable section

theorem normalised {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (hv : v ≠ 0) : ‖(‖v‖)⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem projection_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v u : E) (hu : ‖u‖ = 1) :
    inner ℝ (v - (inner ℝ v u : ℝ) • u) u = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring

theorem derivative_orthogonal (x y z : ℝ → ℝ) (x' y' z' t : ℝ) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t)
    (h : ∀ s, x s * x s + y s * y s + z s * z s = 1) : x t * x' + y t * y' + z t * z' = 0 := by
  have h1 := ((hx.mul hx).add (hy.mul hy)).add (hz.mul hz)
  have h2 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
  have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (x' * x t + x t * x' + (y' * y t + y t * y') + (z' * z t + z t * z')) t := by
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simpa using (h s).symm
  have h4 := h2.unique h3
  linarith

theorem polar_r (p : ℝ) : HasDerivAt Real.cos (-Real.sin p) p ∧ HasDerivAt Real.sin (Real.cos p) p :=
  ⟨Real.hasDerivAt_cos p, Real.hasDerivAt_sin p⟩

theorem polar_phi (p : ℝ) : HasDerivAt (fun q => -Real.sin q) (-Real.cos p) p := (Real.hasDerivAt_sin p).neg

/-- r̂ = (c, s), φ̂ = (−s, c); second derivative of r c with c' = −s w, s' = c w -/
theorem polar_acceleration_x (r r1 r2 w w1 c s : ℝ) :
    r2 * c + r1 * (-s * w) + (r1 * w * (-s) + r * w1 * (-s) + r * w * (-c * w)) = (r2 - r * w ^ 2) * c + (r * w1 + 2 * r1 * w) * (-s) := by ring

theorem spherical_unit (t p : ℝ) : (Real.sin t * Real.cos p) ^ 2 + (Real.sin t * Real.sin p) ^ 2 + Real.cos t ^ 2 = 1 := by
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 := Real.sin_sq_add_cos_sq p
  linear_combination h1 + Real.sin t ^ 2 * h2

theorem spherical_orthogonal (t p : ℝ) :
    Real.sin t * Real.cos p * (Real.cos t * Real.cos p) + Real.sin t * Real.sin p * (Real.cos t * Real.sin p) + Real.cos t * (-Real.sin t) = 0 := by
  have h2 := Real.sin_sq_add_cos_sq p
  linear_combination Real.sin t * Real.cos t * h2

theorem quaternion_square (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (⟨0, x, y, z⟩ : Quaternion ℝ) * ⟨0, x, y, z⟩ = ⟨-1, 0, 0, 0⟩ := by
  ext <;> simp <;> first | linarith | ring

theorem examples : (3 / 5 : ℚ) ^ 2 + (4 / 5) ^ 2 = 1 ∧ (2 / 3 : ℚ) ^ 2 + (-1 / 3) ^ 2 + (2 / 3) ^ 2 = 1 ∧ (2 : ℚ) ^ 2 + 3 ^ 2 + 6 ^ 2 = 7 ^ 2 ∧
    |(2 * 1 - 1 + 2 * 1 - 9 : ℚ)| / 3 = 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [abs_of_neg]

end

end WikiPhysics.UnitVector
