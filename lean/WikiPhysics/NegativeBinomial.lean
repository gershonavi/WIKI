import WikiPhysics.Basic

/-!
# Negative binomial distribution — התפלגות בינומית שלילית

* Experimental axiom: Greenwood and Yule (1920) counted 447 of 647 workers with no accident. The bar of 12 is OURS:
  one binomial standard deviation, √(647·0.69·0.31) ≈ 11.8.
  `geometric_within_error_bar`: r = 1 with the observed mean 301/647 gives 647/(1 + μ) = 441.6, inside.
  `poisson_excluded`: 647 e^{−μ} < 435, outside. (The fitted r is 0.95; r = 1 is used so that no real power is needed.)
* `coin`, `sales_ten`, `sales_eight`, `binomial_link`, `mean_one`, `var_one`, `variance_forms`, `data`, `shape`,
  `unbiased`, `rna`: worked numbers and algebra. The gamma mixture integral is not proved.
* `mode_tie`: P(5) = P(6) for r = 5, p = 0.4. `cluster_mean`: (−r ln p)·(q/(−p ln p)) = rq/p. `cluster_generating`: the compound-Poisson generating function.
* `genes`: the two variances of the worked expression example. `poisson_limit_values`: P(0) for μ = 2.
-/

namespace WikiPhysics.NegativeBinomial

def nb (r k : ℕ) (p : ℚ) : ℚ := (Nat.choose (k + r - 1) k : ℚ) * p ^ r * (1 - p) ^ k

theorem coin : nb 3 0 (1 / 2) = 1 / 8 ∧ nb 3 1 (1 / 2) = 3 / 16 ∧ nb 3 2 (1 / 2) = 3 / 16 ∧
    nb 3 3 (1 / 2) = 5 / 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [nb, Nat.choose]

theorem sales_ten : (0.1003 : ℚ) < nb 5 5 (2 / 5) ∧ nb 5 5 (2 / 5) < 0.1004 := by
  constructor <;> norm_num [nb, Nat.choose]

theorem binomial_link : nb 5 0 (2 / 5) + nb 5 1 (2 / 5) + nb 5 2 (2 / 5) + nb 5 3 (2 / 5) =
    56 * (2 / 5) ^ 5 * (3 / 5) ^ 3 + 28 * (2 / 5) ^ 6 * (3 / 5) ^ 2 + 8 * (2 / 5) ^ 7 * (3 / 5) + (2 / 5) ^ 8 := by
  norm_num [nb, Nat.choose]

noncomputable section

theorem mean_one (p m : ℝ) (hp : p ≠ 0) (h : m = (1 - p) * (1 + m)) : m = (1 - p) / p := by
  rw [eq_div_iff hp]; linear_combination h

theorem var_one (p m s : ℝ) (hp : p ≠ 0) (hm : m * p = 1 - p) (h : s = (1 - p) * (1 + 2 * m + s)) :
    (s - m ^ 2) * p ^ 2 = 1 - p := by
  have h1 : s * p = (1 - p) * (1 + 2 * m) := by linear_combination h
  linear_combination p * h1 + (2 * (1 - p) - (m * p + (1 - p))) * hm

theorem variance_forms (μ r : ℝ) (hr : 0 < r) (hμ : 0 < μ) : μ / (r / (r + μ)) = μ + μ ^ 2 / r := by
  have h1 : r ≠ 0 := hr.ne'
  have h2 : r + μ ≠ 0 := by positivity
  field_simp

theorem data : (132 + 2 * 42 + 3 * 21 + 4 * 3 + 5 * 2 : ℕ) = 301 ∧ (447 + 132 + 42 + 21 + 3 + 2 : ℕ) = 647 ∧
    (132 + 4 * 42 + 9 * 21 + 16 * 3 + 25 * 2 : ℕ) = 587 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num

def mu : ℝ := 301 / 647
def var : ℝ := (587 / 647 - mu ^ 2) * (647 / 646)

theorem shape : (0.95 : ℝ) < mu ^ 2 / (var - mu) ∧ mu ^ 2 / (var - mu) < (0.96 : ℝ) := by
  unfold var mu; constructor <;> norm_num

/-- Expected number of workers with no accident, as estimated by the 1920 count. -/
axiom N0 : ℝ
/-- 447 ± 12 (one binomial standard deviation, our bar). -/
axiom N0_bar : 435 ≤ N0 ∧ N0 ≤ 459

theorem geometric_within_error_bar : 435 ≤ 647 / (1 + mu) ∧ 647 / (1 + mu) ≤ 459 ∧ |647 / (1 + mu) - N0| ≤ 24 := by
  obtain ⟨h1, h2⟩ := N0_bar
  have a : (435 : ℝ) ≤ 647 / (1 + mu) := by unfold mu; norm_num
  have b : 647 / (1 + mu) ≤ (459 : ℝ) := by unfold mu; norm_num
  refine ⟨a, b, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem poisson_excluded : 647 * Real.exp (-mu) < N0 := by
  obtain ⟨h1, _⟩ := N0_bar
  have h2 : 1 + mu + mu ^ 2 / 2 ≤ Real.exp mu := Real.quadratic_le_exp_of_nonneg (by unfold mu; norm_num)
  have h3 : (1.57 : ℝ) < 1 + mu + mu ^ 2 / 2 := by unfold mu; norm_num
  have h4 : (1.57 : ℝ) < Real.exp mu := lt_of_lt_of_le h3 h2
  have h5 : 647 * Real.exp (-mu) < 435 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos mu)]
    linarith
  linarith

theorem unbiased : (3 - 1 : ℚ) / (10 - 1) = 2 / 9 := by norm_num

theorem rna : (317 : ℝ) ^ 2 < 1000 + 0.1 * 1000 ^ 2 ∧ (1000 + 0.1 * 1000 ^ 2 : ℝ) < 318 ^ 2 := by
  constructor <;> norm_num

theorem mode_tie : (Nat.choose 9 5 : ℚ) * 0.4 ^ 5 * 0.6 ^ 5 = Nat.choose 10 6 * 0.4 ^ 5 * 0.6 ^ 6 := by
  have h1 : Nat.choose 9 5 = 126 := by decide
  have h2 : Nat.choose 10 6 = 210 := by decide
  rw [h1, h2]; norm_num

theorem cluster_mean (r p q l : ℝ) (hp : p ≠ 0) (hl : l ≠ 0) : (-r * l) * (q / (-p * l)) = r * q / p := by
  first | (field_simp; done) | (field_simp; ring)

theorem cluster_generating (r p s : ℝ) (hp : 0 < p) (hs : 0 < s) (hl : Real.log p ≠ 0) :
    Real.exp (-r * Real.log p * (Real.log s / Real.log p - 1)) = Real.exp (r * (Real.log p - Real.log s)) := by
  congr 1
  have e : Real.log p * (Real.log s / Real.log p) = Real.log s := by
    rw [mul_comm, div_mul_cancel₀ _ hl]
  linear_combination (-r) * e

theorem genes : ((1000 + 1300) / 3 : ℝ) < 27.7 ^ 2 ∧ (300 : ℝ) ^ 2 < (1000 + 100000 + (1300 + 169000)) / 3 ∧
    ((1000 + 100000 + (1300 + 169000)) / 3 : ℝ) < 301 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem poisson_limit_values : |(1 / (1 + 2 / 10) ^ 10 : ℝ) - 0.1615| < 0.0001 ∧ |(1 / (1 + 2 / 100) ^ 100 : ℝ) - 0.1380| < 0.0001 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end

end WikiPhysics.NegativeBinomial
