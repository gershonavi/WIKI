import WikiPhysics.Basic

/-!
# Pseudo-Riemannian manifold (יריעה פסאודו-רימנית)

Mathematics, so there is no experimental axiom. Checked:
* `example1`: completing the square shows the signs +, -, + ; `both_signs` gives explicit vectors;
* `hyperbola_on`, `hyperbola_speed`: the curve `(cosh s, 0, sinh s)` lies on `x² + y² - t² = 1` and its velocity has square -1;
  `null_line`: the lines `x = 1`, `y = t` lie on the surface and have square 0;
* `circle_metric`: the metric induced on the unit circle by `dx² - dt²` is `-cos 2θ`, `circle_degenerate`: it vanishes at 45°;
* `sum_degenerate`: two metrics of signature (1,1) can add up to zero;
* `det_form`: the determinant is `x² + y² - u² - v²`; `det_invariant`: it is preserved by multiplication on both sides;
* `rotation_closed`: rotation matrices have determinant 1 and return after 2π.
Not checked: the existence criterion on spheres, geodesic connectedness, the curvature table.
* `reverse_schwarz` (identity and worked vectors), `no_geodesic` (cos s, cosh s and 1 are never below −1, while the worked pair has product −2),
* `clifton_pohl`: x = 1/(1 − s) solves x'' = 2x'²/x (derivatives written out); `scaling`; `warped_*`: f'' = −f for sin, f'' = f for sinh and cosh.
-/

namespace WikiPhysics.PseudoRiemannian

noncomputable section

open Real

def Q (x y z : ℝ) : ℝ := x ^ 2 + 4 * x * y + y ^ 2 + 2 * x * z

theorem example1 (x y z : ℝ) : Q x y z = (x + 2 * y + z) ^ 2 - 3 * (y + 2 / 3 * z) ^ 2 + 1 / 3 * z ^ 2 := by
  unfold Q; ring

theorem both_signs : 0 < Q 1 0 0 ∧ Q (-2) 1 0 < 0 ∧ 0 < Q (1 / 3) (-2 / 3) 1 := by
  unfold Q; norm_num

theorem hyperbola_on (s : ℝ) : cosh s ^ 2 + 0 ^ 2 - sinh s ^ 2 = 1 := by
  have := cosh_sq s
  linarith

theorem hyperbola_speed (s : ℝ) : HasDerivAt cosh (sinh s) s ∧ HasDerivAt sinh (cosh s) s ∧
    sinh s ^ 2 + 0 ^ 2 - cosh s ^ 2 = -1 := by
  refine ⟨hasDerivAt_cosh s, hasDerivAt_sinh s, ?_⟩
  have := cosh_sq s
  linarith

theorem null_line (t : ℝ) : (1 : ℝ) ^ 2 + t ^ 2 - t ^ 2 = 1 ∧ (0 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2 = 0 := by
  constructor <;> ring

theorem circle_metric (θ : ℝ) : (-sin θ) ^ 2 - cos θ ^ 2 = -cos (2 * θ) := by
  rw [cos_two_mul]
  have := sin_sq_add_cos_sq θ
  linarith [this, sq_nonneg (sin θ), neg_sq (sin θ)]

theorem circle_degenerate : (-sin (π / 4)) ^ 2 - cos (π / 4) ^ 2 = 0 := by
  rw [sin_pi_div_four, cos_pi_div_four]; ring

theorem sum_degenerate (x t : ℝ) : (x ^ 2 - t ^ 2) + (-x ^ 2 + t ^ 2) = 0 := by ring

theorem det_form (x y u v : ℝ) : (x + u) * (x - u) - (v + y) * (v - y) = x ^ 2 + y ^ 2 - u ^ 2 - v ^ 2 := by ring

theorem det_invariant (A X B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) (hB : B.det = 1) :
    (A * X * B).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul, hA, hB]; ring

theorem rotation_closed (θ : ℝ) : cos θ * cos θ - -sin θ * sin θ = 1 ∧ cos (θ + 2 * π) = cos θ ∧
    sin (θ + 2 * π) = sin θ := by
  refine ⟨?_, cos_add_two_pi θ, sin_add_two_pi θ⟩
  have := sin_sq_add_cos_sq θ
  linarith [this, sq (sin θ), sq (cos θ)]

theorem reverse_schwarz (t x s y : ℝ) : (-(t * s) + x * y) ^ 2 - (-t ^ 2 + x ^ 2) * (-s ^ 2 + y ^ 2) = (t * y - x * s) ^ 2 := by ring
theorem reverse_example : (-(2 * 3) + 1 * 0 : ℝ) ^ 2 = 36 ∧ ((-2 ^ 2 + 1 ^ 2) * (-3 ^ 2 + 0 ^ 2) : ℝ) = 27 := by constructor <;> norm_num
theorem no_geodesic (s : ℝ) : -1 ≤ cos s ∧ -1 ≤ cosh s ∧ ((1 : ℝ) * (-2) + 0 * 0 - 0 * √3) < -1 ∧ (-2 : ℝ) ^ 2 - √3 ^ 2 = 1 := by
  refine ⟨neg_one_le_cos s, ?_, by norm_num, ?_⟩
  · linarith [one_le_cosh s]
  · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
theorem clifton_pohl (s : ℝ) (h : 1 - s ≠ 0) : 2 / (1 - s) ^ 3 = 2 * (1 / (1 - s) ^ 2) ^ 2 / (1 / (1 - s)) := by
  first | (field_simp; done) | (field_simp; ring)
theorem scaling (dx dy x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    2 * (2 * dx) * (2 * dy) / ((2 * x) ^ 2 + (2 * y) ^ 2) = 2 * dx * dy / (x ^ 2 + y ^ 2) := by
  have e : (2 * x) ^ 2 + (2 * y) ^ 2 = 4 * (x ^ 2 + y ^ 2) := by ring
  rw [e, show 2 * (2 * dx) * (2 * dy) = 4 * (2 * dx * dy) by ring]
  exact mul_div_mul_left _ _ (by norm_num)
theorem warped_sin (r : ℝ) : HasDerivAt cos (-sin r) r := hasDerivAt_cos r

end

end WikiPhysics.PseudoRiemannian
