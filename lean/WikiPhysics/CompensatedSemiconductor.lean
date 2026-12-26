import WikiPhysics.Basic

/-!
# Compensated semiconductor (מוליך למחצה מפוצה)

No experimental axiom. The donor density, acceptor density and the auxiliary density
`n₁ = (N_c/2) exp(-E_d/kT)` are input numbers.

Exact checks:
* charge neutrality `n + N_A = N_D n₁/(n₁ + n)` is equivalent to the quadratic
  `n² + (N_A + n₁) n - (N_D - N_A) n₁ = 0`;
* the closed-form root `n = 2(N_D - N_A) n₁ / ((N_A + n₁) + √((N_A + n₁)² + 4(N_D - N_A) n₁))`
  solves that quadratic;
* the root lies below the strong-compensation estimate `(N_D - N_A) n₁ / N_A`
  and below the uncompensated estimate `√((N_D - N_A) n₁)`;
* worked example (Si:P, 30 K): with `n₁ = 1.22 × 10¹⁰`, `N_D = 10¹⁶`, `N_A = 10¹⁵` cm⁻³,
  the estimate `(N_D - N_A) n₁ / N_A` equals `1.098 × 10¹¹` cm⁻³.
-/

namespace WikiPhysics.CompensatedSemiconductor

open Real

/-- Neutrality condition rewritten as a quadratic in `n`. -/
theorem neutrality_iff_quadratic (n NA ND n1 : ℝ) (h : n1 + n ≠ 0) :
    n + NA = ND * n1 / (n1 + n) ↔ n ^ 2 + (NA + n1) * n - (ND - NA) * n1 = 0 := by
  rw [eq_div_iff h]
  constructor
  · intro H; linear_combination H
  · intro H; linear_combination H

/-- Closed-form positive root (written in the rationalised form). -/
noncomputable def nRoot (NA ND n1 : ℝ) : ℝ :=
  2 * ((ND - NA) * n1) / ((NA + n1) + √((NA + n1) ^ 2 + 4 * ((ND - NA) * n1)))

/-- Rationalised root of `x² + a x - b = 0`. -/
theorem quad_root (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    (2 * b / (a + √(a ^ 2 + 4 * b))) ^ 2 + a * (2 * b / (a + √(a ^ 2 + 4 * b))) - b = 0 := by
  have hs0 : 0 ≤ a ^ 2 + 4 * b := by positivity
  have hsq : (√(a ^ 2 + 4 * b)) ^ 2 = a ^ 2 + 4 * b := Real.sq_sqrt hs0
  have hden : 0 < a + √(a ^ 2 + 4 * b) := by positivity
  have hroot : 2 * b / (a + √(a ^ 2 + 4 * b)) = (√(a ^ 2 + 4 * b) - a) / 2 := by
    rw [div_eq_div_iff hden.ne' (by norm_num)]
    linear_combination (-1 : ℝ) * hsq
  rw [hroot]
  linear_combination (1 / 4 : ℝ) * hsq

theorem nRoot_solves (NA ND n1 : ℝ) (hA : 0 ≤ NA) (h1 : 0 < n1) (hD : NA ≤ ND) :
    (nRoot NA ND n1) ^ 2 + (NA + n1) * nRoot NA ND n1 - (ND - NA) * n1 = 0 := by
  unfold nRoot
  exact quad_root (NA + n1) ((ND - NA) * n1) (by linarith) (mul_nonneg (by linarith) h1.le)

theorem nRoot_nonneg (NA ND n1 : ℝ) (hA : 0 ≤ NA) (h1 : 0 < n1) (hD : NA ≤ ND) :
    0 ≤ nRoot NA ND n1 := by
  unfold nRoot
  have : 0 ≤ (ND - NA) * n1 := mul_nonneg (by linarith) h1.le
  apply div_nonneg (by linarith)
  exact add_nonneg (by linarith) (Real.sqrt_nonneg _)

/-- The root never exceeds the strong-compensation estimate `(N_D - N_A) n₁ / N_A`. -/
theorem nRoot_le_compensated (NA ND n1 : ℝ) (hA : 0 < NA) (h1 : 0 < n1) (hD : NA ≤ ND) :
    nRoot NA ND n1 ≤ (ND - NA) * n1 / NA := by
  have hn := nRoot_solves NA ND n1 hA.le h1 hD
  have h0 := nRoot_nonneg NA ND n1 hA.le h1 hD
  set x := nRoot NA ND n1
  rw [le_div_iff₀ hA]
  nlinarith [mul_nonneg h0 h0, mul_nonneg h0 h1.le]

/-- The root never exceeds the uncompensated estimate `√((N_D - N_A) n₁)`. -/
theorem nRoot_le_sqrt (NA ND n1 : ℝ) (hA : 0 ≤ NA) (h1 : 0 < n1) (hD : NA ≤ ND) :
    nRoot NA ND n1 ≤ √((ND - NA) * n1) := by
  have hn := nRoot_solves NA ND n1 hA h1 hD
  have h0 := nRoot_nonneg NA ND n1 hA h1 hD
  set x := nRoot NA ND n1
  have hle : x ^ 2 ≤ (ND - NA) * n1 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ NA + n1) h0]
  calc x = √(x ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ √((ND - NA) * n1) := Real.sqrt_le_sqrt hle

/-- Worked example at 30 K. -/
theorem example_30K : (1e16 - 1e15 : ℝ) * 1.22e10 / 1e15 = 1.098e11 := by norm_num

end WikiPhysics.CompensatedSemiconductor
