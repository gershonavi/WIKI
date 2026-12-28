import WikiPhysics.Basic

/-!
# Logarithm — לוגריתם

**Experimental axiom:** the half-life of carbon-14, 5700 ± 30 years (evaluated value, published standard uncertainty).
* `iceman_age`: a fraction 0.53 of the original ¹⁴C gives an age between 5180 and 5270 years. The fraction is quoted, without a bar.

Mathematics: `product_rule`, `power_rule`, `change_of_base`, `sum_rule_fails`, `ln_le` (ln x ≤ x − 1), `area_scaling`
(∫_x^{xy} dt/t = ln y), `derivative`, `ln_two_series` (five terms of the series at x = 1/3), `digits` (2¹⁰⁰⁰ has 302 digits), `ten_powers`
(2¹⁰ against 10³, 3⁴ against 80), `binary_search`, `log_two_three` (101 < 64·log₂3 < 102), `benford_sum`,
`discrete_log`, `complex_log`.

**Not checked:** the historical statements, the scales (decibel, pH, magnitudes) as physical definitions, the prime number theorem.
-/

namespace WikiPhysics.LogarithmMain

noncomputable section

axiom halfLife : ℝ
/-- years -/
axiom halfLife_bar : (pm 5700 30).mem halfLife

theorem product_rule (b x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) : Real.logb b (x * y) = Real.logb b x + Real.logb b y :=
  Real.logb_mul hx hy

theorem power_rule (x : ℝ) (k : ℕ) : Real.log (x ^ k) = k * Real.log x := by
  rw [Real.log_pow]

theorem change_of_base (b x : ℝ) : Real.logb b x = Real.log x / Real.log b := rfl

theorem ln_le (x : ℝ) (h : 0 < x) : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos h

theorem derivative (x : ℝ) (h : x ≠ 0) : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log h

theorem area_scaling (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : ∫ t in x..(x * y), t⁻¹ = Real.log y := by
  rw [integral_inv_of_pos hx (mul_pos hx hy), mul_div_cancel_left₀ y hx.ne']

theorem sum_rule_fails : (100 : ℝ) + 100 ≠ 100 * 100 := by norm_num

theorem ln_two_series : |2 * (1 / 3 + (1 / 3) ^ 3 / 3 + (1 / 3) ^ 5 / 5 + (1 / 3) ^ 7 / 7 + (1 / 3) ^ 9 / 9) - Real.log 2| < 0.000002 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  rw [abs_lt]; constructor <;> (norm_num; linarith)

/-- 10³⁰¹ ≤ 2¹⁰⁰⁰ < 10³⁰², with the powers split -/
theorem digits : (10 ^ 100) ^ 3 * 10 ≤ (2 ^ 200) ^ 5 ∧ (2 ^ 200) ^ 5 < (10 ^ 100) ^ 3 * 100 := by constructor <;> norm_num

theorem ten_powers : (10 : ℕ) ^ 3 < 2 ^ 10 ∧ 2 ^ 10 < 10 ^ 3 + 25 ∧ 3 ^ 4 = 81 := by norm_num

theorem binary_search : 10 ^ 6 ≤ 2 ^ 20 ∧ 2 ^ 19 < 10 ^ 6 := by norm_num

theorem discrete_log : 2 ^ 8 % 13 = 9 ∧ (Finset.range 12).image (fun k => 2 ^ k % 13) = Finset.Icc 1 12 := by decide

theorem complex_log : Complex.log (-1) = Real.pi * Complex.I := Complex.log_neg_one

/-- the binary digits 1.100101 of log₂ 3 -/
theorem log_two_three : (2 : ℕ) ^ 101 < 3 ^ 64 ∧ 3 ^ 64 < 2 ^ 102 := by norm_num

theorem benford_sum : (∏ d ∈ Finset.Icc (1 : ℕ) 9, (1 + 1 / (d : ℚ))) = 10 := by
  norm_num [Finset.prod_Icc_succ_top]

lemma log_ratio : (0.9154 : ℝ) < Real.log (1 / 0.53) / Real.log 2 ∧ Real.log (1 / 0.53) / Real.log 2 < 0.9168 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have : Real.log ((2 : ℝ) ^ 65) < Real.log ((1 / 0.53 : ℝ) ^ 71) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    rw [lt_div_iff₀ hp]; linarith
  · have : Real.log ((1 / 0.53 : ℝ) ^ 12) < Real.log ((2 : ℝ) ^ 11) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    rw [div_lt_iff₀ hp]; linarith

theorem iceman_age : (5180 : ℝ) < halfLife * (Real.log (1 / 0.53) / Real.log 2) ∧
    halfLife * (Real.log (1 / 0.53) / Real.log 2) < 5270 := by
  obtain ⟨a, b⟩ := log_ratio
  have h1 : (5700 : ℝ) - 30 ≤ halfLife := halfLife_bar.1
  have h2 : halfLife ≤ (5700 : ℝ) + 30 := halfLife_bar.2
  constructor <;> nlinarith

theorem doubling_five_percent : (1.05 : ℝ) ^ 14 < 2 ∧ 2 < (1.05 : ℝ) ^ 15 := by constructor <;> norm_num

end

end WikiPhysics.LogarithmMain
