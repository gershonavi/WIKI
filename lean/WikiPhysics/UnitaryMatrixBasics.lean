import WikiPhysics.Basic

/-!
# Unitary matrix — מטריצה אוניטרית

* No experimental axiom: a mathematical subject.
* `mul_unitary`, `inner_preserved`: general statements for every order n.
* `example_unitary`, `eigen_plus`, `eigen_minus`: the matrix (1/5)(3, 4i; 4i, 3).
* `norm_two`: the general 2×2 form preserves length. `hadamard_sq`, `parameters`, `parseval`, `cayley`, `average`.
* The spectral theorem and the parameter count as a dimension are not proved here (the count is only the arithmetic).
* `rabi_unitary`: cos² + sin² = 1 for the two-level evolution. `householder`: the reflection taking (3,4) to (5,0), and P² = I.
-/

namespace WikiPhysics.UnitaryMatrixBasics

open Matrix

noncomputable section

theorem mul_unitary {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) :
    (U * W)ᴴ * (U * W) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U W, hU, Matrix.one_mul, hW]

theorem inner_preserved {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) (x y : Fin n → ℂ) :
    star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]

def U5 : Matrix (Fin 2) (Fin 2) ℂ := !![⟨3 / 5, 0⟩, ⟨0, 4 / 5⟩; ⟨0, 4 / 5⟩, ⟨3 / 5, 0⟩]

theorem example_unitary : U5ᴴ * U5 = 1 := by
  unfold U5
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

theorem eigen_plus : U5 *ᵥ ![1, 1] = (⟨3 / 5, 4 / 5⟩ : ℂ) • ![1, 1] := by
  unfold U5
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff]

theorem eigen_minus : U5 *ᵥ ![1, -1] = (⟨3 / 5, -(4 / 5)⟩ : ℂ) • ![1, -1] := by
  unfold U5
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff]

theorem eigen_modulus : ((3 : ℝ) / 5) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num

theorem det_example : (3 / 5 : ℂ) * (3 / 5) - 4 / 5 * Complex.I * (4 / 5 * Complex.I) = 1 := by
  linear_combination (-16 / 25 : ℂ) * Complex.I_mul_I

/-- a = p + iq, b = r + is, x = x₁ + ix₂, y = y₁ + iy₂: |ax + by|² + |−b̄x + āy|² = (|a|² + |b|²)(|x|² + |y|²). -/
theorem norm_two (p q r s x1 x2 y1 y2 : ℝ) :
    ((p * x1 - q * x2 + r * y1 - s * y2) ^ 2 + (p * x2 + q * x1 + r * y2 + s * y1) ^ 2) +
    ((-r * x1 - s * x2 + p * y1 + q * y2) ^ 2 + (-r * x2 + s * x1 + p * y2 - q * y1) ^ 2) =
    (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) * (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2) := by ring

theorem hadamard_sq : ((1 : ℝ) / 2) • (!![1, 1; 1, -1] * !![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem parameters (n : ℤ) : 2 * n ^ 2 - n - n * (n - 1) = n ^ 2 := by ring

theorem parseval : (1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 4 ^ 2 : ℚ) = 30 ∧
    ((10 ^ 2 + (2 ^ 2 + 2 ^ 2) + 2 ^ 2 + (2 ^ 2 + 2 ^ 2)) / 4 : ℚ) = 30 := by constructor <;> norm_num

theorem cayley : (1 + Complex.I / 2) = (3 / 5 + 4 / 5 * Complex.I) * (1 - Complex.I / 2) := by
  linear_combination (2 / 5 : ℂ) * Complex.I_mul_I

theorem average (t : ℝ) : (((Real.cos t + Real.cos (-t)) / 2 : ℝ)) = Real.cos t ∧
    (((Real.sin t + Real.sin (-t)) / 2 : ℝ)) = 0 := by
  constructor
  · rw [Real.cos_neg]; ring
  · rw [Real.sin_neg]; ring

theorem rabi_unitary (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 ∧ Real.sin (Real.pi / 2) ^ 2 = 1 := by
  constructor
  · rw [add_comm]; exact Real.sin_sq_add_cos_sq x
  · rw [Real.sin_pi_div_two]; norm_num

theorem householder : (0.6 * 3 + 0.8 * 4 : ℚ) = 5 ∧ (0.8 * 3 - 0.6 * 4 : ℚ) = 0 ∧ (0.6 ^ 2 + 0.8 ^ 2 : ℚ) = 1 ∧
    (0.6 * 0.8 + 0.8 * (-0.6) : ℚ) = 0 ∧ (1 - 2 * (-2) ^ 2 / 20 : ℚ) = 0.6 ∧ (0 - 2 * ((-2) * 4) / 20 : ℚ) = 0.8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.UnitaryMatrixBasics
