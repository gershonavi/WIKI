import Mathlib

/-!
# Special orthogonal group — החבורה האורתוגונלית המיוחדת

* `example_is_rotation`, `example_is_reflection`: the two 0.6/0.8 matrices.
* `det_sq`: RᵀR = 1 forces det R² = 1, for every n.
* `length_preserved`: RᵀR = 1 gives (Rv)·(Rv) = v·v, for every n.
* `parameter_count`: n² − n(n+1)/2 = n(n−1)/2; `planes_equal_axes`: this equals n only for n = 3.
* `two_reflections`: reflecting the angle φ in mirrors at 0 and θ gives φ + 2θ.
* `generator_square`: the planar generator A satisfies A² = −1.
* `cyclic_trace`: trace 0 means cos θ = −1/2.
* `tensor_split`, `broken_directions`, `radial_power`: the counting and the l(l+n−2) rule.
* `spinor_period`: cos(θ/2) changes sign after 2π and returns after 4π.

No experimental axiom: the article is about a mathematical group. The topology of SO(n), the surjectivity
of the exponential and the Cartan–Dieudonné theorem are quoted, not proved here.
-/

namespace WikiPhysics.SpecialOrthogonalGroup

noncomputable section

open Real Matrix

theorem example_is_rotation : (0.6 : ℝ) ^ 2 + 0.8 ^ 2 = 1 ∧ (0.6 : ℝ) * (-0.8) + 0.8 * 0.6 = 0 ∧
    (0.6 : ℝ) * 0.6 - (-0.8) * 0.8 = 1 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem example_is_reflection : (0.6 : ℝ) * (-0.6) - 0.8 * 0.8 = -1 := by norm_num

theorem det_sq {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (h : Rᵀ * R = 1) : R.det * R.det = 1 := by
  have := congrArg Matrix.det h
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this

theorem length_preserved {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (h : Rᵀ * R = 1)
    (v : Fin n → ℝ) : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

theorem parameter_count (n : ℝ) : n ^ 2 - n * (n + 1) / 2 = n * (n - 1) / 2 := by ring

theorem planes_equal_axes (n : ℝ) (hn : n ≠ 0) (h : n * (n - 1) / 2 = n) : n = 3 := by
  have h1 : n * (n - 3) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hn
  · linarith

theorem two_reflections (phi theta : ℝ) : 2 * theta - (-phi) = phi + 2 * theta := by ring

/-- the generator acts as (x, y) ↦ (−y, x); applying it twice gives the opposite vector -/
theorem generator_square (x y : ℝ) :
    (fun p : ℝ × ℝ => (-p.2, p.1)) ((fun p : ℝ × ℝ => (-p.2, p.1)) (x, y)) = (-x, -y) := rfl

theorem cyclic_trace (c : ℝ) (h : 1 + 2 * c = 0) : c = -1 / 2 := by linarith

theorem tensor_split (n : ℝ) : 1 + n * (n - 1) / 2 + (n * (n + 1) / 2 - 1) = n ^ 2 := by ring

theorem broken_directions (n : ℝ) :
    n * (n - 1) / 2 - (n - 1) * (n - 2) / 2 = n - 1 := by ring

/-- radial Laplacian on r^l: l(l−1) from the second derivative and (n−1)l from the first -/
theorem radial_power (l n : ℝ) : l * (l - 1) + (n - 1) * l = l * (l + n - 2) := by ring

theorem hydrogen_link (l : ℝ) : l * (l + 4 - 2) + 1 = (l + 1) ^ 2 := by ring

theorem spinor_period (t : ℝ) :
    Real.cos ((t + 2 * π) / 2) = -Real.cos (t / 2) ∧
    Real.cos ((t + 4 * π) / 2) = Real.cos (t / 2) := by
  constructor
  · rw [show (t + 2 * π) / 2 = t / 2 + π by ring, Real.cos_add_pi]
  · rw [show (t + 4 * π) / 2 = t / 2 + 2 * π by ring, Real.cos_add_two_pi]

theorem so10_family : 10 * 9 / 2 = 45 ∧ 2 ^ 5 / 2 = 16 := by constructor <;> norm_num

end

end WikiPhysics.SpecialOrthogonalGroup
