import WikiPhysics.Basic

/-!
# Bernoulli numbers — מספרי ברנולי

* `sum_one` … `sum_four`: the closed formulas for 1^m + … + n^m, m ≤ 4, for every n.
* `recursion_*`: Σ_{k ≤ m} C(m+1, k) B_k = 0 for m = 2, 4, 6, 8, 10, 12 with the tabulated values.
* `bernoulli_1000`: the polynomial S₁₀ at n = 1000.
* `akiyama_tanigawa`; `zeta_two`, `zeta_four` (Mathlib).
* `gamma_table`: the corrections 1/108, 1/9720, 1/183708 for N = 3.
* `von_staudt_12`, `kummer_32`, `b10_from_zeta`.

**Experimental axiom, published bar:** the Casimir coefficient K = (1.22 ± 0.18)·10⁻²⁷ N m² (Bressi et al. 2002).
`casimir_within_error_bar`: π h c/480 = π² ħ c/240 lies inside it.

**Not proved here:** the formula for general m, Kummer's theorem, the derivation of the Casimir force.
-/

namespace WikiPhysics.BernoulliNumberBasics

noncomputable section

open Finset

/-- in units of 10⁻²⁷ N m² -/
axiom KC : ℝ
axiom KC_bar : (pm 1.22 0.18).mem KC

theorem sum_one (n : ℕ) : ∑ k ∈ range (n + 1), (k : ℚ) = n ^ 2 / 2 + n / 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_two (n : ℕ) : ∑ k ∈ range (n + 1), (k : ℚ) ^ 2 = n ^ 3 / 3 + n ^ 2 / 2 + n / 6 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_three (n : ℕ) : ∑ k ∈ range (n + 1), (k : ℚ) ^ 3 = n ^ 4 / 4 + n ^ 3 / 2 + n ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_four (n : ℕ) : ∑ k ∈ range (n + 1), (k : ℚ) ^ 4 = n ^ 5 / 5 + n ^ 4 / 2 + n ^ 3 / 3 - n / 30 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_ten (n : ℕ) : ∑ k ∈ range (n + 1), (k : ℚ) ^ 10 =
    n ^ 11 / 11 + n ^ 10 / 2 + 5 / 6 * n ^ 9 - n ^ 7 + n ^ 5 - n ^ 3 / 2 + 5 / 66 * n := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

theorem bernoulli_1000 : ((1000 : ℚ) ^ 11 / 11 + 1000 ^ 10 / 2 + 5 / 6 * 1000 ^ 9 - 1000 ^ 7 + 1000 ^ 5 - 1000 ^ 3 / 2 + 5 / 66 * 1000) =
    91409924241424243424241924242500 := by norm_num

theorem recursion_small : (1 : ℚ) + 2 * (-1 / 2) = 0 ∧ (1 : ℚ) + 3 * (-1 / 2) + 3 * (1 / 6) = 0 ∧
    (1 : ℚ) + 5 * (-1 / 2) + 10 * (1 / 6) + 5 * (-1 / 30) = 0 ∧
    (1 : ℚ) + 7 * (-1 / 2) + 21 * (1 / 6) + 35 * (-1 / 30) + 7 * (1 / 42) = 0 := by norm_num

theorem recursion_large : (1 : ℚ) + 9 * (-1 / 2) + 36 * (1 / 6) + 126 * (-1 / 30) + 84 * (1 / 42) + 9 * (-1 / 30) = 0 ∧
    (1 : ℚ) + 11 * (-1 / 2) + 55 * (1 / 6) + 330 * (-1 / 30) + 462 * (1 / 42) + 165 * (-1 / 30) + 11 * (5 / 66) = 0 ∧
    (1 : ℚ) + 13 * (-1 / 2) + 78 * (1 / 6) + 715 * (-1 / 30) + 1716 * (1 / 42) + 1287 * (-1 / 30) + 286 * (5 / 66) + 13 * (-691 / 2730) = 0 := by norm_num

theorem akiyama_tanigawa : (1 : ℚ) * (1 / 2 - 1 / 3) = 1 / 6 ∧ (2 : ℚ) * (1 / 3 - 1 / 4) = 1 / 6 ∧ (3 : ℚ) * (1 / 4 - 1 / 5) = 3 / 20 ∧
    (1 : ℚ) * (1 / 6 - 1 / 6) = 0 ∧ (2 : ℚ) * (1 / 6 - 3 / 20) = 1 / 30 ∧ (1 : ℚ) * (0 - 1 / 30) = -1 / 30 := by norm_num

theorem zeta_two : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two

theorem zeta_four : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := riemannZeta_four

theorem gamma_table : (1 / 6 : ℚ) / (2 * 3 ^ 2) = 1 / 108 ∧ (-1 / 30 : ℚ) / (4 * 3 ^ 4) = -1 / 9720 ∧ (1 / 42 : ℚ) / (6 * 3 ^ 6) = 1 / 183708 := by norm_num

theorem von_staudt_12 : (-691 / 2730 : ℚ) + 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 13 = 1 ∧ (2 * 3 * 5 * 7 * 13 : ℕ) = 2730 := by norm_num

theorem kummer_32 : (37 * 683 * 305065927 : ℕ) = 7709321041217 := by norm_num

/-- 2 · 10! /(2π)^10 · ζ(10) with π and ζ(10) between bounds, times 66, is within 0.001 of 5 -/
theorem b10_from_zeta : (4.999 : ℝ) < 66 * (2 * 3628800 / (2 * 3.141593) ^ 10 * 1.00099) ∧ (66 : ℝ) * (2 * 3628800 / (2 * 3.141592) ^ 10 * 1.001) < 5.001 := by
  constructor <;> norm_num

/-- π h c/480 in units of 10⁻²⁷ N m² -/
def casimir : ℝ := Real.pi * WikiPhysics.h * c / 480 * 1e27

theorem casimir_value : (1.299 : ℝ) < casimir ∧ casimir < 1.301 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : casimir = Real.pi * (6.62607015e-34 * 299792458 / 480 * 1e27) := by
    unfold casimir WikiPhysics.h c; ring
  have h1 : (0.4138 : ℝ) < 6.62607015e-34 * 299792458 / 480 * 1e27 := by norm_num
  have h2 : (6.62607015e-34 : ℝ) * 299792458 / 480 * 1e27 < 0.4139 := by norm_num
  rw [e]
  constructor <;> nlinarith

theorem casimir_within_error_bar : (pm 1.22 0.18).mem casimir := by
  obtain ⟨a, b⟩ := casimir_value
  constructor
  · show (1.22 : ℝ) - 0.18 ≤ _; linarith
  · show _ ≤ (1.22 : ℝ) + 0.18; linarith

theorem force_not_zero : 0 < KC := by
  obtain ⟨a, b⟩ := KC_bar
  dsimp only [pm] at a
  linarith

end

end WikiPhysics.BernoulliNumberBasics
