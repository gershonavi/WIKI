import WikiPhysics.Basic

/-!
# Self-adjoint operator (אופרטור צמוד לעצמו)

Checks of the worked examples of the article. Pure mathematics: no experimental axiom.

* **Real expectation values**: for a 2×2 Hermitian matrix `[[a, b], [conj b, d]]` with real
  `a, d`, the quadratic form `⟨x, Ax⟩` equals its own complex conjugate (symbolic).
* **Worked 2×2 example** `A = [[2, 1 − i], [1 + i, 3]]`: characteristic polynomial
  `λ² − 5λ + 4 = (λ − 1)(λ − 4)` (since `|1 − i|² = 2`); eigenvectors `(−1 + i, 1)` for 1 and
  `(1, 1 + i)` for 4 (all four component equations checked); the two eigenvectors are
  orthogonal.
* **Momentum on an interval with twisted boundary condition** `f(1) = e^{iθ} f(0)`:
  the eigenfunctions `e^{ipx}` with `p = θ + 2πn` satisfy the boundary condition.
* **Robin condition on the half-line** `f'(0) = α f(0)`, `α < 0`: `f = e^{αx}` (decaying) has
  `f'(x) = α f(x)` and `−f'' = −α² f`, a bound state with energy `−α²`.
-/

namespace WikiPhysics.SelfAdjointOperator

open Complex

/-- `⟨x, A x⟩` for a 2×2 Hermitian matrix. -/
noncomputable def quad (a d : ℝ) (b x y : ℂ) : ℂ :=
  (starRingEnd ℂ) x * ((a : ℂ) * x + b * y) + (starRingEnd ℂ) y * ((starRingEnd ℂ) b * x + (d : ℂ) * y)

theorem quad_real (a d : ℝ) (b x y : ℂ) : (starRingEnd ℂ) (quad a d b x y) = quad a d b x y := by
  unfold quad
  first
    | (simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring)
    | (simp [map_add, map_mul, Complex.conj_ofReal]; ring)
    | simp [map_add, map_mul, Complex.conj_ofReal]

theorem char_poly (l : ℂ) : (2 - l) * (3 - l) - (1 - I) * (1 + I) = (l - 1) * (l - 4) := by
  linear_combination I_sq

theorem eig1_row1 : (2 : ℂ) * (-1 + I) + (1 - I) * 1 = 1 * (-1 + I) := by ring
theorem eig1_row2 : (1 + I) * (-1 + I) + (3 : ℂ) * 1 = 1 * 1 := by
  linear_combination I_sq
theorem eig4_row1 : (2 : ℂ) * 1 + (1 - I) * (1 + I) = 4 * 1 := by
  linear_combination (-1 : ℂ) * I_sq
theorem eig4_row2 : (1 + I) * 1 + (3 : ℂ) * (1 + I) = 4 * (1 + I) := by ring

/-- `⟨v₁, v₂⟩ = conj(−1 + i)·1 + conj(1)·(1 + i) = 0`. -/
theorem eigvec_orthogonal : (starRingEnd ℂ) (-1 + I) * 1 + (starRingEnd ℂ) 1 * (1 + I) = 0 := by
  first | (simp [map_add, map_neg, Complex.conj_I]; ring) | simp [map_add, map_neg, Complex.conj_I]

/-- Twisted boundary condition: `e^{i(θ + 2πn)} = e^{iθ}`. -/
theorem twisted_bc (θ : ℝ) (n : ℤ) :
    Complex.exp (I * ((θ : ℂ) + 2 * Real.pi * n)) = Complex.exp (I * θ) := by
  rw [show I * ((θ : ℂ) + 2 * Real.pi * n) = I * θ + n * (2 * Real.pi * I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Robin bound state: derivative of `e^{αx}`. -/
theorem robin_deriv (α x : ℝ) : HasDerivAt (fun x => Real.exp (α * x)) (α * Real.exp (α * x)) x := by
  have := ((hasDerivAt_id x).const_mul α).exp
  convert this using 1
  first | (simp; ring) | simp | ring

theorem robin_second (α x : ℝ) :
    HasDerivAt (fun x => α * Real.exp (α * x)) (α ^ 2 * Real.exp (α * x)) x := by
  have := (robin_deriv α x).const_mul α
  convert this using 1
  first | ring | (simp; ring)

end WikiPhysics.SelfAdjointOperator
