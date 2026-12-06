import WikiPhysics.Basic

/-!
# Tensor derivatives (continuum mechanics) — verified identities and worked numbers

This article is mathematical; the file checks the identities and the worked numbers (no experimental axiom).

* Jacobi's formula in 2-D: det(A + αT) = det A + α·tr(adj(A)·T) + α² det T, so the derivative at α = 0 is
  tr(adj A · T) = det A · tr(A⁻¹T); worked example A = [[2,1],[½,3]], T = [[1,−½],[0.8,0.4]] → 3.25;
* characteristic polynomial: det(λI + A) = λ³ + I₁λ² + I₂λ + I₃ for A = diag(a,b,c);
* Cayley–Hamilton in 2-D: A² − (tr A)A + (det A)I = 0 (the 2-D analogue of ∂I₃/∂A);
* derivative of the inverse: (A + αT)(A⁻¹ − αA⁻¹TA⁻¹) = I − α²TA⁻¹TA⁻¹ (scalar check);
* small strain: det(I + ε) = 1 + tr ε + O(ε²) for a diagonal ε;
* Lamé thick cylinder (a = 0.1 m, b = 0.2 m, p = 10 MPa): σ_θθ(a) = 16.67 MPa, σ_rr(a) = −10 MPa,
  and σ_rr = A − B/r², σ_θθ = A + B/r² satisfies dσ_rr/dr + (σ_rr − σ_θθ)/r = 0.
-/

namespace WikiPhysics.TensorDerivative

theorem jacobi_2x2 (a b c d p q r s α : ℝ) :
    (a + α * p) * (d + α * s) - (b + α * q) * (c + α * r)
      = (a * d - b * c) + α * ((d * p - b * r) + (a * s - c * q)) + α ^ 2 * (p * s - q * r) := by ring

theorem jacobi_example : (2 : ℝ) * 3 - 1 * 0.5 = 5.5 ∧
    ((3 : ℝ) * 1 - 1 * 0.8) + (2 * 0.4 - 0.5 * (-0.5)) = 3.25 := by
  constructor <;> norm_num

theorem char_poly_diag (a b c l : ℝ) :
    (l + a) * (l + b) * (l + c) = l ^ 3 + (a + b + c) * l ^ 2 + (a * b + b * c + c * a) * l + a * b * c := by ring

theorem cayley_hamilton_2x2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A * A - (A 0 0 + A 1 1) • A + (A 0 0 * A 1 1 - A 0 1 * A 1 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

theorem inverse_derivative_scalar (a t α : ℝ) (ha : a ≠ 0) :
    (a + α * t) * (1 / a - α * (1 / a) * t * (1 / a)) = 1 - α ^ 2 * (t * (1 / a)) ^ 2 := by
  field_simp; ring

theorem small_strain_det (x y z : ℝ) :
    (1 + x) * (1 + y) * (1 + z) = 1 + (x + y + z) + (x * y + y * z + z * x) + x * y * z := by ring

theorem thermal_expansion : (1 + 16.5e-6 * 100 : ℝ) ^ 3 - 1 = 4.958173037125e-3 := by norm_num

theorem lame_constants : (10 : ℝ) * 0.1 ^ 2 / (0.2 ^ 2 - 0.1 ^ 2) = 10 / 3 ∧
    (10 : ℝ) * 0.1 ^ 2 * 0.2 ^ 2 / (0.2 ^ 2 - 0.1 ^ 2) = 2 / 15 ∧
    (10 / 3 : ℝ) + (2 / 15) / 0.1 ^ 2 = 50 / 3 ∧ (10 / 3 : ℝ) - (2 / 15) / 0.1 ^ 2 = -10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Equilibrium: with σ_rr = A − B/r² (derivative 2B/r³) and σ_θθ = A + B/r². -/
theorem lame_equilibrium (A B r : ℝ) (hr : r ≠ 0) :
    2 * B / r ^ 3 + ((A - B / r ^ 2) - (A + B / r ^ 2)) / r = 0 := by
  field_simp; ring

end WikiPhysics.TensorDerivative
