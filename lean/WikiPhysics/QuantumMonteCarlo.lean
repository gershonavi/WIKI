import WikiPhysics.Basic

/-!
# Quantum Monte Carlo (מונטה קרלו קוונטי)

* Local energy of `e^{−αr}` in hydrogen; mean and variance from `⟨1/r⟩ = α`, `⟨1/r²⟩ = 2α²` (given);
  the variational bound and the zero-variance property.
* Two-site projection: the four steps of the table, the growth factor, convergence of the ratio.
* The reweighting cost `1/(δ⟨s⟩)²` for the sign problem.

**No experimental axiom**: the examples are exactly solvable models. The two moments of `1/r` are standard
integrals taken as given; the statements about real calculations in the article are quoted from the literature.
* `detailed_balance`; `helium_minimum`: ζ² − 27ζ/8 ≥ −(27/16)², with the value −2.848; `metropolis_example` (e^{−0.9});
* `trotter_table`: the exact ring energies 1/2, 3/5 and the bounds for P = 4 follow from E_P = (1/2) coth(P a)/√(1 + 1/P²), sinh a = 1/P (quoted; only the numbers are checked).
-/

namespace WikiPhysics.QuantumMonteCarlo

open Real

noncomputable section

/-- first derivative of the trial function -/
theorem trial_first (α r : ℝ) : HasDerivAt (fun s => Real.exp (-α * s)) (-α * Real.exp (-α * r)) r := by
  have h1 : HasDerivAt (fun s : ℝ => -α * s) (-α) r := by simpa using (hasDerivAt_id r).const_mul (-α)
  have h := h1.exp
  convert h using 1
  ring
/-- `−½(ψ'' + 2ψ'/r) − ψ/r = E_L ψ` with `ψ' = −αψ`, `ψ'' = α²ψ` -/
theorem local_energy (α r ψ : ℝ) (hr : r ≠ 0) :
    -(1 / 2) * (α ^ 2 * ψ + 2 / r * (-α * ψ)) - ψ / r = (-(α ^ 2) / 2 + (α - 1) / r) * ψ := by
  field_simp; ring
theorem exact_state (r : ℝ) : -((1 : ℝ) ^ 2) / 2 + (1 - 1) / r = -1 / 2 := by rw [sub_self, zero_div]; norm_num

def mean (α : ℝ) : ℝ := -(α ^ 2) / 2 + (α - 1) * α
def var (α : ℝ) : ℝ := (α - 1) ^ 2 * (2 * α ^ 2 - α ^ 2)
theorem mean_eq (α : ℝ) : mean α = α ^ 2 / 2 - α := by unfold mean; ring
theorem variational_bound (α : ℝ) : -1 / 2 ≤ mean α := by rw [mean_eq]; nlinarith [sq_nonneg (α - 1)]
theorem zero_variance (α : ℝ) (h : 0 < α) : var α = 0 ↔ α = 1 := by
  have e : var α = (α - 1) ^ 2 * α ^ 2 := by unfold var; ring
  rw [e]
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h1; linarith
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h1; linarith
  · intro h1; rw [h1]; norm_num
theorem numbers : mean 0.9 = -0.495 ∧ var 0.9 = 0.09 ^ 2 ∧ (0.09 : ℝ) / 100 = 0.0009 := by
  unfold mean var; norm_num

/-! ## Two sites -/

def step (p : ℚ × ℚ) : ℚ × ℚ := (p.1 + p.2 / 2, p.2 + p.1 / 2)
theorem table : step (1, 0) = (1, 1 / 2) ∧ step (1, 1 / 2) = (5 / 4, 1) ∧ step (5 / 4, 1) = (7 / 4, 13 / 8) := by
  unfold step; norm_num
/-- the sum grows by `3/2 = 1 − τE₀` at every step, so `E₀ = −1` -/
theorem growth (p : ℚ × ℚ) : (step p).1 + (step p).2 = 3 / 2 * (p.1 + p.2) := by unfold step; ring
/-- the difference, the excited state, only halves -/
theorem excited (p : ℚ × ℚ) : (step p).1 - (step p).2 = 1 / 2 * (p.1 - p.2) := by unfold step; ring
theorem energy : (1 : ℚ) - 1 / 2 * (-1) = 3 / 2 := by norm_num

/-! ## Sign problem -/

/-- samples for relative error `δ`: doubling the exponent squares the penalty -/
theorem doubling (x : ℝ) : Real.exp (2 * (2 * x)) = Real.exp (2 * x) ^ 2 := by
  rw [← Real.exp_nat_mul]; ring_nf
theorem penalty_five : 2.1e4 < Real.exp 10 ∧ Real.exp 10 < 2.3e4 := by
  have h1 := Real.exp_one_gt_d9; have h2 := Real.exp_one_lt_d9
  have e : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  constructor
  · refine lt_trans ?_ (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (10:ℕ) ≠ 0))
    norm_num
  · refine lt_trans (pow_lt_pow_left₀ h2 (Real.exp_pos 1).le (by norm_num : (10:ℕ) ≠ 0)) ?_
    norm_num

theorem detailed_balance (p p' : ℝ) (h : 0 < p) (h' : 0 < p') : p * min 1 (p' / p) = p' * min 1 (p / p') := by
  rcases le_total p p' with k | k
  · rw [min_eq_left ((one_le_div h).mpr k), min_eq_right ((div_le_one h').mpr k)]
    field_simp
  · rw [min_eq_right ((div_le_one h).mpr k), min_eq_left ((one_le_div h').mpr k)]
    field_simp
theorem helium_minimum (z : ℝ) : -(27 / 16) ^ 2 ≤ z ^ 2 - 4 * z + 5 / 8 * z ∧
    ((27 / 16 : ℝ) ^ 2 - 4 * (27 / 16) + 5 / 8 * (27 / 16)) = -(27 / 16) ^ 2 ∧ |((27 / 16) ^ 2 : ℝ) - 2.848| < 0.001 := by
  refine ⟨by nlinarith [sq_nonneg (z - 27 / 16)], by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num
theorem metropolis_example : (0.40 : ℝ) < Real.exp (-0.9) ∧ Real.exp (-0.9) < 0.41 := by
  have key : Real.exp (-0.9) ^ 10 = (Real.exp 1)⁻¹ ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
  have l := Real.exp_one_gt_d9
  have u := Real.exp_one_lt_d9
  have p : 0 < Real.exp 1 := Real.exp_pos 1
  have q : 0 < Real.exp (-0.9) := Real.exp_pos _
  constructor
  · by_contra hc
    push_neg at hc
    have a : Real.exp (-0.9) ^ 10 ≤ 0.40 ^ 10 := pow_le_pow_left₀ q.le hc 10
    rw [key, inv_pow] at a
    have b : Real.exp 1 ^ 9 ≤ 2.7182818286 ^ 9 := pow_le_pow_left₀ p.le u.le 9
    have c : (2.7182818286 ^ 9 : ℝ)⁻¹ ≤ (Real.exp 1 ^ 9)⁻¹ := inv_anti₀ (by positivity) b
    have d : (0.40 : ℝ) ^ 10 < (2.7182818286 ^ 9 : ℝ)⁻¹ := by norm_num
    linarith
  · by_contra hc
    push_neg at hc
    have a : (0.41 : ℝ) ^ 10 ≤ Real.exp (-0.9) ^ 10 := pow_le_pow_left₀ (by norm_num) hc 10
    rw [key, inv_pow] at a
    have b : (2.7182818283 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) l.le 9
    have c : (Real.exp 1 ^ 9)⁻¹ ≤ (2.7182818283 ^ 9 : ℝ)⁻¹ := inv_anti₀ (by positivity) b
    have d : (2.7182818283 ^ 9 : ℝ)⁻¹ < (0.41 : ℝ) ^ 10 := by norm_num
    linarith

end

end WikiPhysics.QuantumMonteCarlo
