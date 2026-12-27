import Mathlib

/-!
# Theta function — פונקציית תטא

* `period_one`, `quasi_period`: ϑ(z+1;τ) = ϑ(z;τ) and ϑ(z+τ;τ) = e^{−πi(τ+2z)}ϑ(z;τ), for Mathlib's
  `jacobiTheta₂`, which is the series of the article (`definition`).
* `inversion`: Σ e^{−πtn²} = t^{−1/2} Σ e^{−πn²/t} for t > 0 (Mathlib's Poisson summation).
* `product_recursion`: a_{n+1} = q^{2n+1}a_n gives a_n = q^{n²}a_0, the key step of the triple product.
* `r2_five`, `r2_twentyfive`, `r2_three`: the lattice-point counts 8, 12, 0 by exhaustive search.
* `square_expansion`: (1+2q+2q⁴)² = 1+4q+4q²+4q⁴+8q⁵+4q⁸.
* `jacobi_identity_numeric`: truncated at q = 1/10, θ₂⁴ + θ₄⁴ and θ₃⁴ differ by less than 10⁻⁷.
* `theta_near_one`: 1 + 2q + 2q⁴ at q = 0.0432139 squares to between 1.1803 and 1.1804 (the 90° pendulum);
  q = e^{−π} is entered as a number.
Not proved here: the full triple product, Jacobi's formula for r₂, and the zeta functional equation.
No experimental axiom: the article is pure mathematics.
-/

namespace WikiPhysics.ThetaFunctionArticle

noncomputable section

open Real

theorem definition (z τ : ℂ) :
    jacobiTheta₂ z τ = ∑' n : ℤ, Complex.exp (2 * π * Complex.I * n * z + π * Complex.I * n ^ 2 * τ) := rfl

theorem period_one (z τ : ℂ) : jacobiTheta₂ (z + 1) τ = jacobiTheta₂ z τ :=
  jacobiTheta₂_add_left z τ

theorem quasi_period (z τ : ℂ) :
    jacobiTheta₂ (z + τ) τ = Complex.exp (-π * Complex.I * (τ + 2 * z)) * jacobiTheta₂ z τ :=
  jacobiTheta₂_add_left' z τ

theorem inversion (t : ℝ) (ht : 0 < t) :
    (∑' n : ℤ, Real.exp (-π * t * (n : ℝ) ^ 2))
      = 1 / t ^ (1 / 2 : ℝ) * ∑' n : ℤ, Real.exp (-π / t * (n : ℝ) ^ 2) :=
  Real.tsum_exp_neg_mul_int_sq ht

theorem product_recursion (a : ℕ → ℝ) (q : ℝ) (h : ∀ n, a (n + 1) = q ^ (2 * n + 1) * a n) (n : ℕ) :
    a n = q ^ (n ^ 2) * a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih]; ring

/-- Number of integer pairs with a² + b² = N and |a|,|b| ≤ 5. -/
def r2 (N : ℤ) : ℕ :=
  ((Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = N)).card

theorem r2_five : r2 5 = 8 := by unfold r2; decide +kernel
theorem r2_twentyfive : r2 25 = 12 := by unfold r2; decide +kernel
theorem r2_three : r2 3 = 0 := by unfold r2; decide +kernel

theorem square_expansion (q : ℝ) :
    (1 + 2 * q + 2 * q ^ 4) ^ 2 = 1 + 4 * q + 4 * q ^ 2 + 4 * q ^ 4 + 8 * q ^ 5 + 4 * q ^ 8 := by ring

theorem jacobi_identity_numeric :
    |(16 * 0.1 * (1 + 0.1 ^ 2 + 0.1 ^ 6) ^ 4 + (1 - 2 * 0.1 + 2 * 0.1 ^ 4) ^ 4
      - (1 + 2 * 0.1 + 2 * 0.1 ^ 4) ^ 4 : ℝ)| < 1 / 10000000 := by
  rw [abs_lt]; constructor <;> norm_num

theorem theta_near_one :
    (1.1803 : ℝ) < (1 + 2 * 0.0432139 + 2 * 0.0432139 ^ 4) ^ 2 ∧
      (1 + 2 * 0.0432139 + 2 * 0.0432139 ^ 4) ^ 2 < (1.1804 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.ThetaFunctionArticle
