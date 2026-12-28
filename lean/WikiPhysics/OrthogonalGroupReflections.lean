import WikiPhysics.Basic

/-!
# Orthogonal group O(n) (חבורה אורתוגונלית)

No experimental axiom: the article is about a mathematical group. (Physical statements in it, such as parity violation
or the universality classes of the O(N) model, are described, not checked.)

Proved:
* `det_sq`: an orthogonal matrix over a commutative ring has `det² = 1`; `det_pm_one` over ℝ;
* `reflection_length`: `x - 2(x·n)n` has the length of `x` when `|n| = 1` (three components); `reflection_example`;
* `two_mirrors`: the product of the reflections in the lines at angles `a` and `b` is the rotation by `2(b-a)`;
* `swap_mirror`: the reflection normal to `v - u` sends `u` to `v` when both have the same length (key step of the
  Cartan–Dieudonné theorem, two components);
* `circle_points`, `O2_F3`: 4, 4, 8 points of `a² + b² = 1` modulo 3, 5, 7, and `|O(2, F₃)| = 8`;
* `cube`: `2³·3! = 48`, `2⁴·4! = 384`; `boost`: a hyperbolic rotation keeps `x² - y²`.

Not proved: the Cartan–Dieudonné theorem in general, the crystallographic restriction, the general count over `F_q`.
-/

namespace WikiPhysics.OrthogonalGroupReflections

open Matrix

theorem det_sq {n : ℕ} {K : Type*} [CommRing K] (Q : Matrix (Fin n) (Fin n) K) (h : Qᵀ * Q = 1) :
    Q.det ^ 2 = 1 := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  rw [pow_two]; exact h1

theorem det_pm_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (h : Qᵀ * Q = 1) : Q.det = 1 ∨ Q.det = -1 := by
  have hx := det_sq Q h
  have h0 : (Q.det - 1) * (Q.det + 1) = 0 := by linear_combination hx
  rcases mul_eq_zero.mp h0 with h1 | h1
  · left; linarith
  · right; linarith

theorem reflection_length (x y z a b c : ℝ) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (x - 2 * (x * a + y * b + z * c) * a) ^ 2 + (y - 2 * (x * a + y * b + z * c) * b) ^ 2 +
      (z - 2 * (x * a + y * b + z * c) * c) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  linear_combination (4 * (x * a + y * b + z * c) ^ 2) * hn

/-- `x = (3,0,0)`, `n = (1,1,1)/√3`: `(x·n) n = (1,1,1)` -/
theorem reflection_example : (3 - 2 * 1 : ℝ) = 1 ∧ (0 - 2 * 1 : ℝ) = -2 ∧ ((1 : ℝ) ^ 2 + (-2) ^ 2 + (-2) ^ 2 = 3 ^ 2) := by
  norm_num

noncomputable def mirror (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * a), Real.sin (2 * a); Real.sin (2 * a), -Real.cos (2 * a)]

noncomputable def rot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

theorem two_mirrors (a b : ℝ) : mirror b * mirror a = rot (2 * (b - a)) := by
  have e : 2 * (b - a) = 2 * b - 2 * a := by ring
  unfold mirror rot
  rw [e, Real.cos_sub, Real.sin_sub]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- reflection normal to `w = v - u`, multiplied by `|w|²` to avoid division -/
theorem swap_mirror (u₁ u₂ v₁ v₂ : ℝ) (h : u₁ ^ 2 + u₂ ^ 2 = v₁ ^ 2 + v₂ ^ 2) :
    ((v₁ - u₁) ^ 2 + (v₂ - u₂) ^ 2) * u₁ - 2 * (u₁ * (v₁ - u₁) + u₂ * (v₂ - u₂)) * (v₁ - u₁) =
      ((v₁ - u₁) ^ 2 + (v₂ - u₂) ^ 2) * v₁ ∧
    ((v₁ - u₁) ^ 2 + (v₂ - u₂) ^ 2) * u₂ - 2 * (u₁ * (v₁ - u₁) + u₂ * (v₂ - u₂)) * (v₂ - u₂) =
      ((v₁ - u₁) ^ 2 + (v₂ - u₂) ^ 2) * v₂ := by
  constructor
  · linear_combination (v₁ - u₁) * h
  · linear_combination (v₂ - u₂) * h

theorem circle_points :
    (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ^ 2 + p.2 ^ 2 = 1)).card = 4 ∧
    (Finset.univ.filter (fun p : ZMod 5 × ZMod 5 => p.1 ^ 2 + p.2 ^ 2 = 1)).card = 4 ∧
    (Finset.univ.filter (fun p : ZMod 7 × ZMod 7 => p.1 ^ 2 + p.2 ^ 2 = 1)).card = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- pairs of orthonormal columns `(a,b)`, `(c,d)` modulo 3 -/
theorem O2_F3 : (Finset.univ.filter (fun p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) =>
    p.1.1 ^ 2 + p.1.2 ^ 2 = 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 = 1 ∧ p.1.1 * p.2.1 + p.1.2 * p.2.2 = 0)).card = 8 := by
  decide +kernel

theorem cube : 2 ^ 3 * Nat.factorial 3 = 48 ∧ 2 ^ 4 * Nat.factorial 4 = 384 := by decide

/-- `C = cosh`, `S = sinh` -/
theorem boost (C S x y : ℝ) (h : C ^ 2 - S ^ 2 = 1) : (C * x + S * y) ^ 2 - (S * x + C * y) ^ 2 = x ^ 2 - y ^ 2 := by
  linear_combination (x ^ 2 - y ^ 2) * h

end WikiPhysics.OrthogonalGroupReflections
