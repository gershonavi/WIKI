import Mathlib

/-!
# Elliptic integral — אינטגרל אליפטי

* `ellipse_integrand`: a² cos² + b² sin² = a²(1 − k² sin²) with k² = (a² − b²)/a².
* `pendulum_energy`: cos θ − cos θ₀ = 2(k² − sin²(θ/2)); `complete_at_zero`: K(0) = E(0) = π/2.
* `gauss_product`, `gauss_square`: the two identities behind the substitution u = (t − ab/t)/2.
* `agm_order`, `agm_quadratic`: the geometric mean is below the arithmetic one, and a₁² − b₁² = (a − b)²/4.
* `agm_step_one` … : bounds for the first steps from 1 and √(1/2); `legendre_symmetric`: 2EK − K² = π/2 at k² = 1/2 for the decimals of the article, to 1e−4.

Pure mathematics; no experimental axiom (the numbers of WGS84 are a model). **Not checked:** the limit of the substitution, Legendre's relation in general, the addition theorem.
-/

namespace WikiPhysics.EllipticIntegral

noncomputable section

def K (k : ℝ) : ℝ := ∫ t in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2)
def E (k : ℝ) : ℝ := ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2)

theorem complete_at_zero : K 0 = Real.pi / 2 ∧ E 0 = Real.pi / 2 := by
  constructor <;> simp [K, E]

theorem ellipse_integrand (a b t : ℝ) (ha : a ≠ 0) :
    a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 = a ^ 2 * (1 - (a ^ 2 - b ^ 2) / a ^ 2 * Real.sin t ^ 2) := by
  have h : a ^ 2 * ((a ^ 2 - b ^ 2) / a ^ 2) = a ^ 2 - b ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 ha)
  have h1 := Real.sin_sq_add_cos_sq t
  linear_combination a ^ 2 * h1 + Real.sin t ^ 2 * h

theorem pendulum_energy (x x0 : ℝ) : Real.cos (2 * x) - Real.cos (2 * x0) = 2 * (Real.sin x0 ^ 2 - Real.sin x ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_two_mul]
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.sin_sq_add_cos_sq x0
  linear_combination 2 * h1 - 2 * h2

/-- with 2u = t − ab/t -/
theorem gauss_product (a b t u : ℝ) (ht : t ≠ 0) (hu : 2 * u = t - a * b / t) :
    (a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2) = t ^ 2 * ((a + b) ^ 2 + 4 * u ^ 2) := by
  have h : 2 * u * t = t ^ 2 - a * b := by
    rw [hu, sub_mul, div_mul_cancel₀ _ ht]; ring
  linear_combination -(2 * u * t + (t ^ 2 - a * b)) * h

theorem gauss_square (p t : ℝ) (ht : t ≠ 0) : ((t - p / t) / 2) ^ 2 + p = ((t + p / t) / 2) ^ 2 := by
  have h : p / t * t = p := div_mul_cancel₀ _ ht
  linear_combination -h

theorem agm_order (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg (a - b)]

theorem agm_quadratic (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 2 - Real.sqrt (a * b) ^ 2 = (a - b) ^ 2 / 4 := by
  rw [Real.sq_sqrt (mul_nonneg ha hb)]; ring

theorem agm_steps : (0.84089641 : ℝ) ^ 4 < 1 / 2 ∧ (1 / 2 : ℝ) < 0.84089642 ^ 4 := by constructor <;> norm_num

theorem legendre_symmetric : |2 * 1.35064 * 1.85407 - (1.85407 : ℝ) ^ 2 - 1.570796| < 1e-4 := by
  rw [abs_lt]; constructor <;> norm_num

theorem series_half : |1.570796 * (1 + 1 / 4 * 0.25 + (3 / 8) ^ 2 * 0.25 ^ 2 + (5 / 16) ^ 2 * 0.25 ^ 3) - (1.6852 : ℝ)| < 1e-4 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.EllipticIntegral
