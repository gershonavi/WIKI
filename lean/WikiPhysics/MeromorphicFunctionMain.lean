import Mathlib

/-!
# Meromorphic function — פונקציה מרומורפית

* `field_operations`: sums, products and quotients of functions meromorphic at a point are meromorphic there (Mathlib);
  `entire_quotient`: a quotient of two entire functions is meromorphic everywhere.
* `gamma_recursion`, `gamma_residue_neg_two`: Γ(z+1) = zΓ(z) and the residue 1/2 of the continuation formula at −2.
* `partial_fractions`, `log_derivative`, `cot_pair`, `breit_wigner`, `tan_values`, `bernoulli_ten`: identities and numbers used in the text.
* `zeta_pole`: (s − 1)ζ(s) → 1 at s = 1 (Mathlib); `arctan_integral`: ∫ dx/(1+x²) over ℝ equals π.
* `cot_quarter`: the partial sums at z = 1/4.

Pure mathematics, so no experimental axiom. **Not proved here:** the residue theorem, the argument principle, Mittag-Leffler's theorem,
Weierstrass factorisation, the statements about elliptic and modular functions.
-/

namespace WikiPhysics.MeromorphicFunctionMain

open Filter Topology

theorem field_operations (f g : ℂ → ℂ) (a : ℂ) (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    MeromorphicAt (f + g) a ∧ MeromorphicAt (f * g) a ∧ MeromorphicAt (f / g) a := ⟨hf.add hg, hf.mul hg, hf.div hg⟩

theorem entire_quotient (f g : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z) (a : ℂ) : MeromorphicAt (f / g) a :=
  (hf a).meromorphicAt.div (hg a).meromorphicAt

theorem gamma_recursion (z : ℂ) (h : z ≠ 0) : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z h

/-- (z+2)/(z(z+1)(z+2)) at z = −2 -/
theorem gamma_residue_neg_two : (1 : ℚ) / ((-2) * (-2 + 1)) = 1 / 2 ∧ (-1 : ℚ) ^ 2 / 2 = 1 / 2 := by norm_num

theorem partial_fractions (z : ℂ) (h1 : z - 1 ≠ 0) (h2 : z + 1 ≠ 0) :
    z ^ 3 / ((z - 1) * (z + 1)) = z + 1 / 2 / (z - 1) + 1 / 2 / (z + 1) := by
  field_simp
  ring

/-- f = (z−a)^m g gives f'/f = m/(z−a) + g'/g -/
theorem log_derivative (u g g' : ℂ) (m : ℕ) (hu : u ≠ 0) (hg : g ≠ 0) :
    ((m + 1 : ℂ) * u ^ m * g + u ^ (m + 1) * g') / (u ^ (m + 1) * g) = (m + 1) / u + g' / g := by
  rw [div_add_div _ _ hu hg, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hu) hg) (mul_ne_zero hu hg)]
  ring

theorem cot_pair (z n : ℂ) (h1 : z - n ≠ 0) (h2 : z + n ≠ 0) : 1 / (z - n) + 1 / (z + n) = 2 * z / (z ^ 2 - n ^ 2) := by
  have h3 : z ^ 2 - n ^ 2 ≠ 0 := by
    have : z ^ 2 - n ^ 2 = (z - n) * (z + n) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  ring

theorem cot_quarter : |(4 : ℝ) + 2 * (1 / 4) / (1 / 16 - 1) + 2 * (1 / 4) / (1 / 16 - 4) + 2 * (1 / 4) / (1 / 16 - 9) +
    2 * (1 / 4) / (1 / 16 - 16) - 3.2524| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

/-- q = e^{2iz}: the equation tan z = w becomes q = (1+iw)/(1−iw) -/
theorem tan_values (q w : ℂ) (h1 : q + 1 ≠ 0) (h : w = -Complex.I * (q - 1) / (q + 1)) : q * (1 - Complex.I * w) = 1 + Complex.I * w := by
  have h2 : w * (q + 1) = -Complex.I * (q - 1) := by rw [h, div_mul_cancel₀ _ h1]
  linear_combination (-Complex.I) * h2 + (q - 1) * Complex.I_sq

theorem bernoulli_ten : |(2 * 3628800 / (2 * 3.14159) ^ 10 : ℝ) - 0.07568| < 0.00002 ∧ |(5 / 66 : ℝ) - 0.07576| < 0.00001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem zeta_pole : Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one

theorem arctan_integral : ∫ x : ℝ, (1 + x ^ 2)⁻¹ = Real.pi := integral_univ_inv_one_add_sq

theorem breit_wigner (d g : ℝ) : Complex.normSq (⟨d, g / 2⟩ : ℂ) = d ^ 2 + g ^ 2 / 4 := by
  rw [Complex.normSq_mk]; ring

end WikiPhysics.MeromorphicFunctionMain
