import Mathlib

/-!
# Diophantine approximation — קירוב דיופנטי

* `dirichlet`: for every real ξ and n > 0 there are integers j, k with 0 < k ≤ n and |kξ − j| ≤ 1/(n+1) (Mathlib).
* `infinitely_many`: ξ is irrational iff infinitely many rationals satisfy |ξ − q| < 1/den(q)² (Mathlib).
* `rational_repels`: two different fractions a/b and p/q are at distance at least 1/(bq).
* `sqrt_two_bound`: |√2 − p/q| ≥ 1/(3q²) for every fraction 0 < p/q ≤ 1.58; `golden_integer`: p² − pq − q² ≠ 0;
  `golden_bound`: if |p/q − φ| = δ/q² then 1 ≤ δ(√5 + δ/q²).
* `thue_factor`, `thue_lower`: the factorisation of x³ − 2y³ and the bound ¾β²y² of the second factor.
* `det_step`, `best_combination`: the sign step of p_{n+1}q_n − p_n q_{n+1} and the opposite-signs argument of the best-approximation theorem.
* `pi_355`, `pi_22`: errors of 355/113 and 22/7; `pi_convergents`, `calendar`, `leading_ones`: arithmetic of the examples.

Pure mathematics, so no experimental axiom. The length of the tropical year (365.24219 days) is only quoted.
**Not proved here:** Hurwitz's theorem in full, the theorems of Thue, Siegel, Dyson and Roth, Khinchin's theorem, equidistribution.
-/

namespace WikiPhysics.DiophantineApproximationMain

theorem dirichlet (ξ : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ j k : ℤ, 0 < k ∧ k ≤ n ∧ |(k : ℝ) * ξ - j| ≤ 1 / ((n : ℝ) + 1) :=
  Real.exists_int_int_abs_mul_sub_le ξ hn

theorem infinitely_many (ξ : ℝ) :
    {q : ℚ | |ξ - q| < 1 / (q.den : ℝ) ^ 2}.Infinite ↔ Irrational ξ :=
  Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational ξ

theorem rational_repels (a b p q : ℤ) (hb : 0 < b) (hq : 0 < q) (hne : a * q - b * p ≠ 0) :
    1 / ((b : ℝ) * q) ≤ |(a : ℝ) / b - p / q| := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ |((a * q - b * p : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have h2 : (a : ℝ) / b - p / q = ((a * q - b * p : ℤ) : ℝ) / ((b : ℝ) * q) := by
    push_cast; rw [div_sub_div _ _ hb'.ne' hq'.ne']
  rw [h2, abs_div, abs_of_pos (mul_pos hb' hq')]
  exact div_le_div_of_nonneg_right h1 (mul_pos hb' hq').le

theorem sqrt_two_bound (r Q : ℝ) (hr : 0 < r) (hr2 : r ≤ 1.58) (hQ : 0 < Q) (hint : 1 / Q ≤ |r ^ 2 - 2|) :
    1 / (3 * Q) ≤ |Real.sqrt 2 - r| := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : |r ^ 2 - 2| = |Real.sqrt 2 - r| * (Real.sqrt 2 + r) := by
    have : r ^ 2 - 2 = -((Real.sqrt 2 - r) * (Real.sqrt 2 + r)) := by linear_combination hs
    rw [this, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt 2 + r)]
  have h3 : |Real.sqrt 2 - r| * (Real.sqrt 2 + r) ≤ |Real.sqrt 2 - r| * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h4 : 1 / (3 * Q) = 1 / Q / 3 := by ring
  rw [h4]; linarith

theorem golden_factor (x : ℝ) : x ^ 2 - x - 1 = (x - (1 + Real.sqrt 5) / 2) * (x - (1 + Real.sqrt 5) / 2 + Real.sqrt 5) := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4) * h

theorem golden_bound (t Q : ℝ) (hQ : 0 < Q) (d : ℝ) (hd : |t| = d / Q)
    (hint : 1 / Q ≤ |t * (t + Real.sqrt 5)|) : 1 ≤ d * (Real.sqrt 5 + d / Q) := by
  have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h1 : |t + Real.sqrt 5| ≤ |t| + Real.sqrt 5 := by
    calc |t + Real.sqrt 5| ≤ |t| + |Real.sqrt 5| := abs_add_le _ _
      _ = |t| + Real.sqrt 5 := by rw [abs_of_nonneg h5]
  have h2 : 1 / Q ≤ |t| * (|t| + Real.sqrt 5) := by
    rw [abs_mul] at hint
    exact hint.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  rw [hd] at h2
  have h3 : 1 / Q * Q ≤ d / Q * (d / Q + Real.sqrt 5) * Q := mul_le_mul_of_nonneg_right h2 hQ.le
  have h4 : 1 / Q * Q = 1 := by field_simp
  have h5 : d / Q * (d / Q + Real.sqrt 5) * Q = d * (Real.sqrt 5 + d / Q) := by
    field_simp; try ring
  linarith

theorem fibonacci_values : (8 : ℤ) ^ 2 - 8 * 5 - 5 ^ 2 = -1 ∧ (13 : ℤ) ^ 2 - 13 * 8 - 8 ^ 2 = 1 ∧
    (21 : ℤ) ^ 2 - 21 * 13 - 13 ^ 2 = -1 := by norm_num

theorem thue_factor (x y b : ℝ) (hb : b ^ 3 = 2) :
    x ^ 3 - 2 * y ^ 3 = (x - b * y) * (x ^ 2 + b * x * y + b ^ 2 * y ^ 2) := by
  linear_combination y ^ 3 * hb

theorem thue_lower (x y b : ℝ) : 3 / 4 * b ^ 2 * y ^ 2 ≤ x ^ 2 + b * x * y + b ^ 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x + b * y / 2)]

theorem det_step (a p q p' q' : ℤ) : (a * p + p') * q - p * (a * q + q') = -(p * q' - p' * q) := by ring

/-- opposite signs of the coefficients and of the errors make the two terms add up -/
theorem best_combination (u v x y : ℝ) (hu : 1 ≤ |u|) (h : 0 ≤ (u * x) * (v * y)) : |x| ≤ |u * x + v * y| := by
  have h1 : |x| ≤ |u * x| := by
    rw [abs_mul]; nlinarith [abs_nonneg x]
  refine h1.trans ?_
  exact sq_le_sq.mp (by nlinarith [sq_nonneg (v * y)])

theorem pi_convergents : (15 : ℤ) * 22 + 3 = 333 ∧ (15 : ℤ) * 7 + 1 = 106 ∧ (333 : ℤ) + 22 = 355 ∧ (106 : ℤ) + 7 = 113 ∧
    (292 : ℤ) * 355 + 333 = 103993 ∧ (292 : ℤ) * 113 + 106 = 33102 ∧ (355 : ℤ) * 106 - 333 * 113 = 1 := by norm_num

theorem pi_355 : |Real.pi - 355 / 113| < 0.0000003 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_lt]; constructor <;> linarith

theorem pi_22 : |Real.pi - 22 / 7| < 0.00127 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  rw [abs_lt]; constructor <;> linarith

/-- days per year that each leap cycle loses against 0.24219 -/
theorem calendar : |(1 / 4 : ℝ) - 0.24219| < 1 / 128 ∧ |(8 / 33 : ℝ) - 0.24219| < 1 / 4260 ∧
    |(97 / 400 : ℝ) - 0.24219| < 1 / 3220 ∧ |(31 / 128 : ℝ) - 0.24219| < 1 / 399000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

/-- thirty of the powers 2⁰ … 2⁹⁹ begin with the digit 1 -/
theorem leading_ones : ((Finset.range 100).filter
    (fun n => ∃ k ∈ Finset.range 31, 10 ^ k ≤ 2 ^ n ∧ 2 ^ n < 2 * 10 ^ k)).card = 30 := by decide +kernel

theorem two_pow_46 : (2 : ℕ) ^ 46 = 70368744177664 := by norm_num

end WikiPhysics.DiophantineApproximationMain
