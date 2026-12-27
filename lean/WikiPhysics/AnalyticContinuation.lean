import Mathlib

/-!
# Analytic continuation — המשכה אנליטית

* `uniqueness`: two functions analytic on a preconnected set that agree near one point agree on the whole set (Mathlib's identity
  theorem, restated).
* `recentred_series`: the re-expanded geometric series about −1/2, evaluated at z = −3/2, sums to 2/5 = 1/(1 + 3/2);
  `original_diverges`: the original series is not summable there.
* `gamma_neg_half`, `gamma_neg_three_half`: Γ(−1/2) = −2√π, Γ(−3/2) = 4√π/3, from Γ(s+1) = sΓ(s).
* `zeta_zero`, `zeta_neg_one`: ζ(0) = −1/2 and ζ(−1) = −1/12 for Mathlib's (analytically continued) ζ;
  `euler_maclaurin_values`: the arithmetic of the elementary formula of the article.
* `sqrt_monodromy`: e^{iθ/2} takes the values 1, −1, 1 at θ = 0, 2π, 4π.
* `gap_series_shift`: g_N+1(z) = z + g_N(z²) for the partial sums of Σ z^(2^n).
* `unstable`: 10⁻⁶·2³⁰ > 1000.

Pure mathematics, so no experimental axiom. **Not proved here:** the monodromy theorem, the gap theorems, the Schwarz reflection
principle, the Euler–Maclaurin remainder formula and the continuation of the prime zeta function.
-/

namespace WikiPhysics.AnalyticContinuation

noncomputable section

open Complex

theorem uniqueness (F G : ℂ → ℂ) (V : Set ℂ) (hF : AnalyticOnNhd ℂ F V) (hG : AnalyticOnNhd ℂ G V)
    (hV : IsPreconnected V) (z0 : ℂ) (h0 : z0 ∈ V) (h : F =ᶠ[nhds z0] G) : Set.EqOn F G V :=
  hF.eqOn_of_preconnected_of_eventuallyEq hG hV h0 h

theorem recentred_series : ∑' k : ℕ, (2 / 3 : ℝ) * (-(2 / 3)) ^ k = 2 / 5 := by
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by rw [abs_lt]; constructor <;> norm_num)]
  norm_num

theorem closed_form : (1 : ℝ) / (1 - (-3 / 2)) = 2 / 5 := by norm_num

theorem original_diverges : ¬ Summable (fun n : ℕ => (-3 / 2 : ℝ) ^ n) := by
  rw [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, not_lt]
  rw [show |(-3 / 2 : ℝ)| = 3 / 2 by rw [abs_of_neg (by norm_num)]; norm_num]
  norm_num

theorem first_coefficient : ∑' k : ℕ, (-(1 / 2) : ℝ) ^ k = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one (by rw [abs_lt]; constructor <;> norm_num)]
  norm_num

theorem gamma_neg_half : Real.Gamma (-1 / 2) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (-1 / 2 : ℝ)) (by norm_num)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

theorem gamma_neg_three_half : Real.Gamma (-3 / 2) = 4 / 3 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (-3 / 2 : ℝ)) (by norm_num)
  rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num, gamma_neg_half] at h
  linarith

theorem zeta_zero : riemannZeta 0 = -1 / 2 := riemannZeta_zero

theorem zeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two] at h
  push_cast at h
  rw [h]; norm_num

theorem euler_maclaurin_values :
    (1 / ((0 : ℚ) - 1) + 1 / 2 + 0 / 12 = -1 / 2) ∧ (1 / ((-1 : ℚ) - 1) + 1 / 2 + (-1) / 12 = -1 / 12) := by
  norm_num

theorem sqrt_monodromy : exp (0 / 2) = 1 ∧ exp (2 * Real.pi * I / 2) = -1 ∧ exp (4 * Real.pi * I / 2) = 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [show 2 * (Real.pi : ℂ) * I / 2 = Real.pi * I by ring]; exact exp_pi_mul_I
  · rw [show 4 * (Real.pi : ℂ) * I / 2 = 2 * Real.pi * I by ring]; exact exp_two_pi_mul_I

theorem gap_series_shift (z : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), z ^ 2 ^ n = z + ∑ n ∈ Finset.range N, (z ^ 2) ^ 2 ^ n := by
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro n _
    rw [← pow_mul, pow_succ, mul_comm 2]

theorem unstable : (1000 : ℝ) < 1e-6 * 2 ^ 30 := by norm_num

end

end WikiPhysics.AnalyticContinuation
