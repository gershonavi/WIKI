import Mathlib

/-!
# Gamma function — פונקציית גמא

Statements about Mathlib's `Real.Gamma`:
* `gamma_factorial`, `recursion`, `gamma_half`, `gamma_three_halves`, `gamma_five_halves`, `gamma_minus_half`.
* `reflection`, `reflection_half`, `duplication`.
Algebra and numbers of the article:
* `beta_example`: 3!·4!/8! = 1/280; `ball_volumes`; `planck_integral`: 6·(π⁴/90) = π⁴/15; `half_derivative`; `poisson_tail`.
* `stirling_correction`: 3598695.62·(1 + 1/120) lies between 3628684 and 3628800.

Pure mathematics, so there is no experimental axiom. **Not proved here:** the Bohr–Mollerup theorem, the Weierstrass product, Stirling's formula
(all three have versions in Mathlib or in textbooks), and the decimal values of Γ(1/4) and Γ(1/3).
-/

namespace WikiPhysics.GammaFunctionBasics

noncomputable section

open Real

theorem gamma_factorial (n : ℕ) : Real.Gamma (n + 1) = n.factorial := Real.Gamma_nat_eq_factorial n

theorem recursion (x : ℝ) (hx : x ≠ 0) : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx

theorem gamma_half : Real.Gamma (1 / 2) = Real.sqrt π := Real.Gamma_one_half_eq

theorem gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
  have h := recursion (1 / 2) (by norm_num)
  rw [gamma_half] at h
  have e : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
  rw [e] at h
  rw [h]; ring

theorem gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * Real.sqrt π := by
  have h := recursion (3 / 2) (by norm_num)
  rw [gamma_three_halves] at h
  have e : (3 / 2 + 1 : ℝ) = 5 / 2 := by norm_num
  rw [e] at h
  rw [h]; ring

theorem gamma_minus_half : Real.Gamma (-1 / 2) = -2 * Real.sqrt π := by
  have h := recursion (-1 / 2) (by norm_num)
  have e : (-1 / 2 + 1 : ℝ) = 1 / 2 := by norm_num
  rw [e, gamma_half] at h
  linarith

theorem reflection (x : ℝ) : Real.Gamma x * Real.Gamma (1 - x) = π / Real.sin (π * x) := Real.Gamma_mul_Gamma_one_sub x

theorem reflection_half : Real.Gamma (1 / 2) ^ 2 = π := by
  rw [gamma_half, Real.sq_sqrt Real.pi_pos.le]

theorem duplication (x : ℝ) : Real.Gamma x * Real.Gamma (x + 1 / 2) = Real.Gamma (2 * x) * 2 ^ (1 - 2 * x) * Real.sqrt π :=
  Real.Gamma_mul_Gamma_add_half x

theorem beta_example : (Nat.factorial 3 : ℚ) * Nat.factorial 4 / Nat.factorial 8 = 1 / 280 := by
  norm_num [Nat.factorial]

/-- the ball of dimension 3: π^{3/2}/Γ(5/2) = 4π/3, written with s = √π -/
theorem ball_three : Real.sqrt π ^ 3 / Real.Gamma (5 / 2) = 4 * π / 3 := by
  rw [gamma_five_halves]
  have hs : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hs) (by norm_num)]
  linear_combination (3 * Real.sqrt π) * h2

/-- V₅ = 8π²/15 lies between 5.26 and 5.27 and is larger than V₄ = π²/2 and V₆ = π³/6 -/
theorem ball_max : (5.26 : ℝ) < 8 * π ^ 2 / 15 ∧ 8 * π ^ 2 / 15 < 5.27 ∧ π ^ 2 / 2 < 8 * π ^ 2 / 15 ∧ π ^ 3 / 6 < 8 * π ^ 2 / 15 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h0 : 0 < π ^ 2 := by positivity
  refine ⟨by nlinarith, by nlinarith, by linarith, ?_⟩
  have e : π ^ 3 = π * π ^ 2 := by ring
  rw [e]
  nlinarith

theorem planck_integral : 6 * (π ^ 4 / 90) = π ^ 4 / 15 := by ring

theorem half_derivative : 2 / Real.sqrt π * (Real.Gamma (3 / 2) / Real.Gamma 1) = 1 := by
  have hs : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [gamma_three_halves, Real.Gamma_one]
  first | (field_simp; done) | (field_simp; ring1)

theorem poisson_tail : (1 : ℚ) + 4 + 4 ^ 2 / 2 = 13 := by norm_num

theorem stirling_correction : (3628684 : ℝ) < 3598695.62 * (1 + 1 / 120) ∧ (3598695.62 : ℝ) * (1 + 1 / 120) < 3628800 := by
  constructor <;> norm_num

theorem log_convex_example : (3 / 4 * Real.sqrt π) ^ 2 < 1 * 2 := by
  have h2 : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have p2 := Real.pi_lt_d4
  have e : (3 / 4 * Real.sqrt π) ^ 2 = 9 / 16 * π := by rw [mul_pow, h2]; norm_num
  rw [e]; linarith

end

end WikiPhysics.GammaFunctionBasics
