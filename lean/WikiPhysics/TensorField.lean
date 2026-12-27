import WikiPhysics.Basic

/-!
# Tensor field — שדה טנזורי

* `polar_metric`: the three components of the flat metric in polar coordinates, from the chain-rule derivatives;
* `polar_partials`: those derivatives themselves;
* `rotation_field`: the field (−y, x) has polar components (0, 1);
* `stress_rotation`: the worked stress tensor, its trace and determinant after a 45° rotation;
* `pairing_invariant`: W_i V^i is unchanged when V transforms with J and W with its inverse (2 dimensions);
* `constant_field_covariant`: the covariant derivatives of a constant field vanish in polar coordinates;
* `boost_invariant`, `boost_example`: E² − B² under a boost;
* `tide_traceless`, `moon_tide`: the tidal tensor and the numbers for the Moon.

**No experimental axiom**: the statements are geometry and algebra. **Not checked:** the coordinate-free definition, the bundle
picture, the failure of the Lie bracket to be a tensor, and the topological statement about the sphere.
-/

namespace WikiPhysics.TensorField

open Real

noncomputable section

theorem polar_partials (r t : ℝ) :
    HasDerivAt (fun s => s * Real.cos t) (Real.cos t) r ∧ HasDerivAt (fun s => s * Real.sin t) (Real.sin t) r ∧
    HasDerivAt (fun s => r * Real.cos s) (-(r * Real.sin t)) t ∧ HasDerivAt (fun s => r * Real.sin s) (r * Real.cos t) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (hasDerivAt_id r).mul_const (Real.cos t)
  · simpa using (hasDerivAt_id r).mul_const (Real.sin t)
  · refine ((Real.hasDerivAt_cos t).const_mul r).congr_deriv ?_
    ring
  · exact (Real.hasDerivAt_sin t).const_mul r

theorem polar_metric (r t : ℝ) :
    Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 ∧
    Real.cos t * -(r * Real.sin t) + Real.sin t * (r * Real.cos t) = 0 ∧
    -(r * Real.sin t) * -(r * Real.sin t) + (r * Real.cos t) * (r * Real.cos t) = r ^ 2 := by
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨by linear_combination h, by ring, by linear_combination r ^ 2 * h⟩

theorem rotation_field (x y r : ℝ) (hr : r ≠ 0) (h : x ^ 2 + y ^ 2 = r ^ 2) :
    (x * (-y) + y * x) / r = 0 ∧ (-y * (-y) + x * x) / r ^ 2 = 1 := by
  constructor
  · rw [show x * (-y) + y * x = 0 by ring, zero_div]
  · rw [show -y * (-y) + x * x = r ^ 2 by linear_combination h, div_self (pow_ne_zero 2 hr)]

/-- R σ Rᵀ with R = (1/√2)[[1,1],[−1,1]] : the factor (1/√2)² = 1/2 is pulled out. -/
theorem stress_rotation :
    (1 / 2 : ℚ) • ((!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℚ) * !![3, 1; 1, 1] * !![1, -1; 1, 1]) = !![3, -1; -1, 1] ∧
    (3 + 1 : ℚ) = 3 + 1 ∧ (3 * 1 - 1 * 1 : ℚ) = 3 * 1 - (-1) * (-1) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- K is the inverse of J, given by the four relations J K = 1. -/
theorem pairing_invariant (a b c d p q r s v1 v2 w1 w2 : ℝ)
    (h1 : p * a + q * c = 1) (h2 : p * b + q * d = 0) (h3 : r * a + s * c = 0) (h4 : r * b + s * d = 1) :
    (w1 * p + w2 * r) * (a * v1 + b * v2) + (w1 * q + w2 * s) * (c * v1 + d * v2) = w1 * v1 + w2 * v2 := by
  linear_combination w1 * v1 * h1 + w1 * v2 * h2 + w2 * v1 * h3 + w2 * v2 * h4

theorem constant_field_covariant (r t : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s => Real.cos s) (-Real.sin t) t ∧
    -Real.sin t + (-r) * (-(Real.sin t / r)) = 0 ∧
    HasDerivAt (fun s => -(Real.sin s / r)) (-(Real.cos t / r)) t ∧
    -(Real.cos t / r) + 1 / r * Real.cos t = 0 ∧
    Real.sin t / r ^ 2 + 1 / r * (-(Real.sin t / r)) = 0 := by
  refine ⟨Real.hasDerivAt_cos t, ?_, ((Real.hasDerivAt_sin t).div_const r).neg, ?_, ?_⟩
  · have : r * (Real.sin t / r) = Real.sin t := by field_simp
    linear_combination this
  · ring
  · ring

theorem boost_invariant (E B v g : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    (g * (E - v * B)) ^ 2 - (g * (B - v * E)) ^ 2 = E ^ 2 - B ^ 2 := by
  linear_combination (E ^ 2 - B ^ 2) * hg

theorem boost_example : (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 ∧ (1.25 : ℝ) * (3 - 0.6 * 0) = 3.75 ∧
    (1.25 : ℝ) * (0 - 0.6 * 3) = -2.25 ∧ (3.75 : ℝ) ^ 2 - (-2.25) ^ 2 = 9 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem tide_traceless (k : ℝ) : 2 * k + -k + -k = 0 := by ring

theorem moon_tide : (1.09e-6 : ℝ) < 2 * (4.90e12 / 3.844e8 ^ 3) * 6.371e6 ∧
    (2 * (4.90e12 / 3.844e8 ^ 3) * 6.371e6 : ℝ) < 1.11e-6 := by
  constructor <;> norm_num

end

end WikiPhysics.TensorField
