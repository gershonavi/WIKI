import Mathlib

/-!
# Partition function in quantum field theory — פונקציית חלוקה

* `complete_square`: −x²/2 + Jx = −(x−J)²/2 + J²/2.
* `pairings`: 3, 15 and 105 pairings of 4, 6 and 8 points as (2n)!/(2ⁿ n!).
* `first_orders`: the coefficients 1/8 and 35/384 of the series for Z(0).
* `connected`: 35/384 − 1/128 = 1/12 = 1/16 + 1/48.
* `two_point`: coefficient check for ⟨x²⟩ = 1 − λ/2 + 2λ²/3 through a product of truncated series.
* `oscillator`: 1/(2 sinh(x/2)) = e^{−x/2}/(1 − e^{−x}).
* `legendre_free`: Γ = Jφ − W with W = J²/2 and φ = J is φ²/2.
* `yukawa_range`: ħc/m_π lies between 1.41 and 1.42 fm.
* `qgp_degrees`: 16 + (7/8)·24 = 37.

No experimental axiom: the checks are combinatorial and algebraic. The functional integral over fields,
the infinite product for sinh and the exact numerical values of the table are not formalised.
-/

namespace WikiPhysics.PartitionFunctionQFT

noncomputable section

theorem complete_square (x J : ℝ) : -x ^ 2 / 2 + J * x = -(x - J) ^ 2 / 2 + J ^ 2 / 2 := by ring

theorem pairings : Nat.factorial 4 / (2 ^ 2 * Nat.factorial 2) = 3 ∧
    Nat.factorial 6 / (2 ^ 3 * Nat.factorial 3) = 15 ∧
    Nat.factorial 8 / (2 ^ 4 * Nat.factorial 4) = 105 := by norm_num [Nat.factorial]

theorem first_orders : (3 / 24 : ℚ) = 1 / 8 ∧ (105 / (2 * 24 ^ 2) : ℚ) = 35 / 384 := by
  constructor <;> norm_num

theorem connected : (35 / 384 - 1 / 2 * (1 / 8) ^ 2 : ℚ) = 1 / 12 ∧
    (1 / 16 + 1 / 48 : ℚ) = 1 / 12 := by constructor <;> norm_num

/-- numerator ⟨x² e^{…}⟩ = 1 − 15λ/24 + 945λ²/1152 equals (1 − λ/2 + 2λ²/3)·Z up to λ³ -/
theorem two_point (l : ℝ) :
    (1 - l / 2 + 2 * l ^ 2 / 3) * (1 - l / 8 + 35 * l ^ 2 / 384)
      - (1 - 15 * l / 24 + 945 * l ^ 2 / 1152)
      = l ^ 3 * (-(35 / 768) - 1 / 12 + 35 / 576 * l) := by ring

theorem series_at_tenth : (1 : ℝ) - 0.1 / 8 + 35 * 0.1 ^ 2 / 384 < 0.98842 ∧
    (0.98841 : ℝ) < 1 - 0.1 / 8 + 35 * 0.1 ^ 2 / 384 := by constructor <;> norm_num

theorem oscillator (x : ℝ) (hx : 0 < x) :
    1 / (2 * Real.sinh (x / 2)) = Real.exp (-(x / 2)) / (1 - Real.exp (-x)) := by
  have h1 : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hd : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at this
    linarith
  rw [div_eq_div_iff (mul_pos two_pos hs).ne' hd.ne', Real.sinh_eq, h1]
  linear_combination -h2

theorem legendre_free (J : ℝ) : J * J - J ^ 2 / 2 = J ^ 2 / 2 := by ring

theorem yukawa_range : (1.41 : ℝ) < 197.327 / 139.57 ∧ 197.327 / 139.57 < (1.42 : ℝ) := by
  constructor <;> norm_num

theorem qgp_degrees : (8 * 2 + 7 / 8 * (2 * 3 * 2 * 2) : ℚ) = 37 := by norm_num

end

end WikiPhysics.PartitionFunctionQFT
