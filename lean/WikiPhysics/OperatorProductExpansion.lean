import Mathlib

/-!
# Operator product expansion — פיתוח מכפלת אופרטורים

* `free_field_expansion`: singular term + φ² term + second-derivative term at x = 0.1 (rational part).
* `cos_taylor_bound`: 4 cos x differs from 4 − 2x² by at most 4·|x|⁴·(5/96) for |x| ≤ 1.
* `TT_double`, `TT_single`: the contraction counting that gives c/2 = 1/2 and the factor 2T.
* `virasoro_central`, `virasoro_linear`: residue algebra behind (c/12)(m³ − m) and m − n.
* `ising_second_order`: 1/32 + 1/8 = 5/32 equals the x² binomial coefficient of (1 − x)^(-1/4).
* `ising_crossing`: x(1−x) is symmetric under x ↔ 1 − x (the quartic root of G is a function of it).
* `condensate_correction`: (2π²/3)·0.012 lies between 0.078 and 0.080.
* `beta_K2CoF4_within_error_bar`, `beta_Rb2CoF4_within_error_bar`: β = Δσ/(2 − Δε) = 1/8.

Experimental axioms (published bars, as tabulated in arXiv:0802.0480, table A1):
β(K₂CoF₄) = 0.123(8), Ikeda & Hirakawa 1974; β(Rb₂CoF₄) = 0.119(8), Samuelsen 1973.
Not proved here: Wick's theorem, convergence of the expansion, and the exact Ising correlator.
-/

namespace WikiPhysics.OperatorProductExpansion

noncomputable section

open Real

theorem free_field_expansion : (4 : ℝ) - 2 * 0.1 ^ 2 = 3.98 := by norm_num

theorem cos_taylor_bound (x : ℝ) (hx : |x| ≤ 1) :
    |4 * Real.cos x - (4 - 2 * x ^ 2)| ≤ 4 * (|x| ^ 4 * (5 / 96)) := by
  have h := Real.cos_bound hx
  have e : 4 * Real.cos x - (4 - 2 * x ^ 2) = 4 * (Real.cos x - (1 - x ^ 2 / 2)) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem TT_double : (-1 / 2 : ℚ) ^ 2 * 2 * (-1) ^ 2 = 1 / 2 := by norm_num

/-- four single contractions, each −1, act on the product that equals −2T -/
theorem TT_single (T : ℝ) : (-1 / 2 : ℝ) ^ 2 * 4 * (-1) * (-2 * T) = 2 * T := by ring

theorem virasoro_central (c m : ℝ) :
    c / 2 * ((m + 1) * m * (m - 1) / 6) = c / 12 * (m ^ 3 - m) := by ring

theorem virasoro_linear (m n : ℝ) : 2 * (m + 1) - (m + n + 2) = m - n := by ring

theorem virasoro_example (c : ℝ) : c / 12 * ((2 : ℝ) ^ 3 - 2) = c / 2 := by ring

/-- stress tensor (two chiral halves, 2h²/c each) plus the first descendants of ε -/
theorem ising_second_order :
    2 * (2 * (1 / 16 : ℚ) ^ 2 / (1 / 2)) + 1 / 4 * (1 / 2) = (1 / 4) * (5 / 4) / 2 := by norm_num

theorem ising_series_at_02 : (1 : ℝ) + 0.2 / 4 + 5 * 0.2 ^ 2 / 32 = 1.05625 := by norm_num

/-- the exact value 0.8^(-1/4) lies between 1.0573 and 1.0575, stated through fourth powers -/
theorem ising_exact_at_02 : (1.0573 : ℝ) ^ 4 * 0.8 < 1 ∧ (1 : ℝ) < 1.0575 ^ 4 * 0.8 := by
  constructor <;> norm_num

theorem ising_crossing (x : ℝ) : x * (1 - x) = (1 - x) * (1 - (1 - x)) := by ring

theorem condensate_correction :
    (0.078 : ℝ) < 2 * π ^ 2 / 3 * 0.012 ∧ 2 * π ^ 2 / 3 * 0.012 < (0.080 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem weak_correction : (4.2 / 80.4 : ℝ) ^ 2 < 0.0028 := by norm_num

/-- β from the scaling dimensions of spin and energy in d dimensions -/
def beta (d Dsigma Deps : ℝ) : ℝ := Dsigma / (d - Deps)

theorem beta_ising : beta 2 (1 / 8) 1 = 1 / 8 := by unfold beta; norm_num

axiom betaK : ℝ
/-- K₂CoF₄: 0.123 ± 0.008 -/
axiom betaK_bar : |betaK - 0.123| ≤ 0.008
axiom betaRb : ℝ
/-- Rb₂CoF₄: 0.119 ± 0.008 -/
axiom betaRb_bar : |betaRb - 0.119| ≤ 0.008

theorem beta_K2CoF4_within_error_bar : |beta 2 (1 / 8) 1 - 0.123| ≤ 0.008 := by
  rw [beta_ising, abs_le]; constructor <;> norm_num

theorem beta_Rb2CoF4_within_error_bar : |beta 2 (1 / 8) 1 - 0.119| ≤ 0.008 := by
  rw [beta_ising, abs_le]; constructor <;> norm_num

/-- the mean-field value 1/2 is excluded by the measurement -/
theorem mean_field_excluded : betaK ≠ 1 / 2 := by
  intro h
  have b := abs_le.mp betaK_bar
  rw [h] at b
  have := b.2
  norm_num at this

end

end WikiPhysics.OperatorProductExpansion
