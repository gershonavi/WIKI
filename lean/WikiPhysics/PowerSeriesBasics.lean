import WikiPhysics.Basic

/-!
# Power series — טור חזקות

* `finite_geometric`, `infinite_geometric`.
* `abel_bound`: |a x^n| ≤ M q^n when |a x0^n| ≤ M and |x| = q |x0|, the step behind the radius of convergence.
* `square_coefficient`: Σ_{k ≤ n} 1 · 1 = n + 1; `x_over_sin`; `sine_recursion`.
* `recentre`, `root_two_partial`, `ln_two_four_terms`, `e_partial`, `machin_partial`, `gauss_integral_partial`.
* `electron_three`, `electron_four`: partial sums of the QED series of the anomalous magnetic moment.

**Experimental axiom, published bar:** a_e = 1159652180.59 ± 0.13 in units of 10⁻¹² (2023). The partial sums are *not* inside the bar;
the theorems bound the difference (51 and 5.6 units). The coefficients 1/2, −0.328478965579, 1.181241456587, −1.912245764 and
1/α = 137.035999206 are entered from memory.

**Not proved here:** Cauchy–Hadamard, Abel's theorem, differentiation term by term.
-/

namespace WikiPhysics.PowerSeriesBasics

noncomputable section

open Finset

/-- in units of 10⁻¹² -/
axiom ae : ℝ
axiom ae_bar : (pm 1159652180.59 0.13).mem ae

theorem finite_geometric (x : ℝ) (N : ℕ) : (1 - x) * ∑ n ∈ range N, x ^ n = 1 - x ^ N := by
  induction N with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

theorem infinite_geometric (x : ℝ) (h : |x| < 1) : HasSum (fun n : ℕ => x ^ n) (1 - x)⁻¹ :=
  hasSum_geometric_of_abs_lt_one h

theorem abel_bound (a x x0 q M : ℝ) (n : ℕ) (hx : |x| = q * |x0|) (hq : 0 ≤ q) (h : |a * x0 ^ n| ≤ M) : |a * x ^ n| ≤ M * q ^ n := by
  have e : |a * x ^ n| = |a * x0 ^ n| * q ^ n := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, hx, mul_pow]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hq n)

theorem square_coefficient (n : ℕ) : ∑ _k ∈ range (n + 1), (1 : ℕ) * 1 = n + 1 := by simp

theorem x_over_sin : (1 / 6 : ℚ) - 1 / 6 = 0 ∧ (7 / 360 : ℚ) - 1 / 6 * (1 / 6) + 1 / 120 = 0 := by norm_num

theorem sine_recursion : (-1 : ℚ) / (3 * 2) = -1 / 6 ∧ (-(-1 / 6) : ℚ) / (5 * 4) = 1 / 120 := by norm_num

theorem ln_two_four_terms : |2 * (1 / 3 + 1 / 81 + 1 / 1215 + 1 / 15309) - Real.log 2| < 1.3e-5 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [abs_lt]
  constructor
  · have : (0.6931348 : ℝ) > 2 * (1 / 3 + 1 / 81 + 1 / 1215 + 1 / 15309) - 0 := by norm_num
    have : (0.6931347 : ℝ) < 2 * (1 / 3 + 1 / 81 + 1 / 1215 + 1 / 15309) := by norm_num
    linarith
  · have : (2 : ℝ) * (1 / 3 + 1 / 81 + 1 / 1215 + 1 / 15309) < 0.6931348 := by norm_num
    linarith

theorem e_partial : |(1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 + 1 / 120 + 1 / 720 + 1 / 5040) - Real.exp 1| < 1 / 35280 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have a : (2.7182539 : ℝ) < 1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 + 1 / 120 + 1 / 720 + 1 / 5040 := by norm_num
  have b : (1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 + 1 / 120 + 1 / 720 + 1 / 5040 : ℝ) < 2.7182540 := by norm_num
  have c1 : (2.8e-5 : ℝ) < 1 / 35280 := by norm_num
  rw [abs_lt]; constructor <;> linarith

theorem machin_partial : (3.14159 : ℝ) < 16 * (1 / 5 - 1 / 375 + 1 / 15625 - 1 / 546875) - 4 * (1 / 239 - 1 / (3 * 239 ^ 3)) ∧
    (16 : ℝ) * (1 / 5 - 1 / 375 + 1 / 15625 - 1 / 546875) - 4 * (1 / 239 - 1 / (3 * 239 ^ 3)) < 3.141593 := by
  constructor <;> norm_num

theorem gauss_integral_partial : (0.74683 : ℝ) < 1 - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216 - 1 / 1320 + 1 / 9360 ∧
    (1 : ℝ) - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216 - 1 / 1320 + 1 / 9360 < 0.74684 := by constructor <;> norm_num

theorem recentre (t : ℝ) : (1 + t) ^ 2 + 2 * (1 + t) + 3 = 6 + 4 * t + t ^ 2 := by ring

theorem root_two_partial : (1.414212 : ℝ) < 7 / 5 * (1 + 1 / 98 - 1 / 19208) ∧ (7 : ℝ) / 5 * (1 + 1 / 98 - 1 / 19208) < 1.414214 ∧ (49 / 25 : ℝ) * (1 + 1 / 49) = 2 := by
  norm_num

theorem golden (s : ℝ) (h : s ^ 2 = 5) : 1 - (s - 1) / 2 - ((s - 1) / 2) ^ 2 = 0 ∧ (s - 1) / 2 * ((s + 1) / 2) = 1 := by
  constructor
  · linear_combination -h / 4
  · linear_combination h / 4

/-- α/π with 1/α = 137.035999206 -/
def ap : ℝ := 1 / (137.035999206 * Real.pi)

theorem ap_bounds : (0.002322819 : ℝ) < ap ∧ ap < 0.002322820 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 137.035999206 * Real.pi := by positivity
  unfold ap
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- first two terms, in units of 10⁻¹²; the second term lowers the value and overshoots the measurement -/
theorem electron_two : 1e12 * (0.5 * ap - 0.328478965579 * ap ^ 2) < ae ∧ ae < 1e12 * (0.5 * ap) := by
  obtain ⟨a1, a2⟩ := ap_bounds
  obtain ⟨b1, b2⟩ := ae_bar
  dsimp only [pm] at b1 b2
  have c1 : (0.002322819 : ℝ) ^ 2 < ap ^ 2 := by gcongr
  constructor
  · have : (1e12 : ℝ) * (0.5 * 0.002322820 - 0.328478965579 * 0.002322819 ^ 2) < 1159652180 := by norm_num
    linarith
  · linarith

/-- the two partial sums with the nine-digit value 0.00232281946370 of α/π -/
theorem electron_three : |1e12 * (0.5 * 0.0023228194637 - 0.328478965579 * 0.0023228194637 ^ 2 + 1.181241456587 * 0.0023228194637 ^ 3) - ae| < 51 := by
  obtain ⟨b1, b2⟩ := ae_bar
  dsimp only [pm] at b1 b2
  have h1 : (1159652230 : ℝ) < 1e12 * (0.5 * 0.0023228194637 - 0.328478965579 * 0.0023228194637 ^ 2 + 1.181241456587 * 0.0023228194637 ^ 3) := by norm_num
  have h2 : (1e12 : ℝ) * (0.5 * 0.0023228194637 - 0.328478965579 * 0.0023228194637 ^ 2 + 1.181241456587 * 0.0023228194637 ^ 3) < 1159652231.4 := by norm_num
  rw [abs_lt]; constructor <;> linarith

theorem electron_four : |1e12 * (0.5 * 0.0023228194637 - 0.328478965579 * 0.0023228194637 ^ 2 + 1.181241456587 * 0.0023228194637 ^ 3 -
    1.912245764 * 0.0023228194637 ^ 4) - ae| < 5.6 := by
  obtain ⟨b1, b2⟩ := ae_bar
  dsimp only [pm] at b1 b2
  have h1 : (1159652175.2 : ℝ) < 1e12 * (0.5 * 0.0023228194637 - 0.328478965579 * 0.0023228194637 ^ 2 + 1.181241456587 * 0.0023228194637 ^ 3 -
    1.912245764 * 0.0023228194637 ^ 4) := by norm_num
  have h2 : (1e12 : ℝ) * (0.5 * 0.0023228194637 - 0.328478965579 * 0.0023228194637 ^ 2 + 1.181241456587 * 0.0023228194637 ^ 3 -
    1.912245764 * 0.0023228194637 ^ 4) < 1159652175.5 := by norm_num
  rw [abs_lt]; constructor <;> linarith

end

end WikiPhysics.PowerSeriesBasics
