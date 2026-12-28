import Mathlib

/-!
# Diffeomorphism — דיפאומורפיזם

* `cube_inverse_not_differentiable`: no left inverse of x³ is differentiable at 0.
* `cube_plus_x`: the derivative of x + x³ is 1 + 3x² ≥ 1.
* `line_to_interval`: y = x/√(1+x²) satisfies |y| < 1 and y²(1 + x²) = x².
* `complex_square`: the Jacobian determinant of (x² − y², 2xy) is 4(x² + y²) and the map identifies ±(x, y).
* `contraction`: |sin a − sin b| ≤ |a − b|, the reason the iteration for the inverse converges.
* `stereographic`: (2t/(t²+1), (t²−1)/(t²+1)) lies on the circle and projects to t.
* `rotation_flow`: composition of rotations adds the angles; `shift_shear`: the two orders differ by s·t.
* `cat_map`: determinant 1, integer inverse, and the eigenvalue equation μ² = 3μ − 1.
* `polar_jacobian`: r cos²θ + r sin²θ = r; `circle_isotopy`.

Pure mathematics, no experimental axiom. **Not proved here:** Hadamard–Caccioppoli, exotic spheres, mapping class groups.
-/

namespace WikiPhysics.Diffeomorphism

noncomputable section

def cube (x : ℝ) : ℝ := x ^ 3

theorem cube_inverse_not_differentiable (g : ℝ → ℝ) (d : ℝ) (hg : ∀ x : ℝ, g (cube x) = x) (h : HasDerivAt g d 0) : False := by
  have h1 : HasDerivAt cube 0 0 := by
    show HasDerivAt (fun x : ℝ => x ^ 3) 0 0
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  have h2 : HasDerivAt g d (cube 0) := by
    have e : cube 0 = 0 := by simp [cube]
    rw [e]; exact h
  have h3 : HasDerivAt (g ∘ cube) (d * 0) 0 := HasDerivAt.comp 0 h2 h1
  have h4 : g ∘ cube = id := funext hg
  rw [h4, mul_zero] at h3
  exact one_ne_zero ((hasDerivAt_id (0 : ℝ)).unique h3)

theorem cube_plus_x (x : ℝ) : HasDerivAt (fun s : ℝ => s + s ^ 3) (1 + 3 * x ^ 2) x ∧ 1 ≤ 1 + 3 * x ^ 2 := by
  constructor
  · simpa using (hasDerivAt_id x).add (hasDerivAt_pow 3 x)
  · nlinarith [sq_nonneg x]

theorem line_to_interval (x : ℝ) : (x / Real.sqrt (1 + x ^ 2)) ^ 2 * (1 + x ^ 2) = x ^ 2 ∧ (x / Real.sqrt (1 + x ^ 2)) ^ 2 < 1 := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hp.le]
  constructor
  · rw [div_mul_cancel₀ _ hp.ne']
  · rw [div_lt_one hp]; linarith

theorem complex_square (x y : ℝ) : (2 * x) * (2 * x) - (-2 * y) * (2 * y) = 4 * (x ^ 2 + y ^ 2) ∧
    (-x) ^ 2 - (-y) ^ 2 = x ^ 2 - y ^ 2 ∧ 2 * (-x) * (-y) = 2 * x * y := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem contraction (a b : ℝ) : |0.3 * Real.sin a - 0.3 * Real.sin b| ≤ 0.3 * |a - b| := by
  have h : |Real.sin a - Real.sin b| ≤ |a - b| := by
    have e : Real.sin a - Real.sin b = 2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2) := Real.sin_sub_sin a b
    have h1 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
    have h2 := Real.abs_cos_le_one ((a + b) / 2)
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)| ≤ 2 * |(a - b) / 2| * 1 := by
          apply mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
      _ = |a - b| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.3)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem stereographic (t : ℝ) : (2 * t / (t ^ 2 + 1)) ^ 2 + ((t ^ 2 - 1) / (t ^ 2 + 1)) ^ 2 = 1 ∧
    2 * t / (t ^ 2 + 1) = t * (1 - (t ^ 2 - 1) / (t ^ 2 + 1)) := by
  have hp : t ^ 2 + 1 ≠ 0 := by positivity
  constructor
  · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hp)]; ring
  · rw [div_eq_iff hp, mul_assoc, sub_mul, div_mul_cancel₀ _ hp]; ring

theorem rotation_flow (x y s t : ℝ) :
    (x * Real.cos t - y * Real.sin t) * Real.cos s - (x * Real.sin t + y * Real.cos t) * Real.sin s
      = x * Real.cos (s + t) - y * Real.sin (s + t) := by
  rw [Real.cos_add, Real.sin_add]; ring

/-- shift by s then shear by t, against the opposite order, from the origin -/
theorem shift_shear (s t : ℝ) : (0 + t * (0 + s)) - (0 + t * 0) = s * t := by ring

theorem cat_map : (!![2, 1; 1, 1] * !![1, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∧
    Matrix.det (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by decide

theorem cat_eigenvalue : ((3 + Real.sqrt 5) / 2) ^ 2 = 3 * ((3 + Real.sqrt 5) / 2) - 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h / 4

theorem polar_jacobian (r θ : ℝ) : Real.cos θ * (r * Real.cos θ) - -(r * Real.sin θ) * Real.sin θ = r := by
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination r * h

theorem circle_isotopy (F : ℝ → ℝ) (hF : ∀ x, F (x + 1) = F x + 1) (s x : ℝ) :
    (1 - s) * F (x + 1) + s * (x + 1) = (1 - s) * F x + s * x + 1 := by rw [hF]; ring

end

end WikiPhysics.Diffeomorphism
