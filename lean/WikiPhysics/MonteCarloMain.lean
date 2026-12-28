import WikiPhysics.Basic

/-!
# Monte Carlo method — שיטת מונטה קרלו

**Experimental axiom:** Wolf's needle experiment (about 1850): 2532 crossings in 5000 throws, L/d = 36/45. The interval for the crossing
probability is the observed frequency ± one binomial standard deviation, 0.5064 ± 0.0071; this statistical bar is **ours**.
* `buffon_within_error_bar`: 2L/(πd) = 1.6/π lies inside.
* `lazzarini`: his numbers give exactly 355/113.

Theory: `buffon_integral`, `variance_of_mean` (algebra of σ²/N), `var_exp`, `antithetic` (values with e bounded by Mathlib),
`detailed_balance`, `stationary`, `two_steps` (the three-state chain), `importance`, `box_muller`, `lcg_full_period`, `break_even`.
**Not checked:** the central limit theorem, convergence of Markov chains in general, the computer runs quoted in the text.
-/

namespace WikiPhysics.MonteCarloMain

noncomputable section

axiom crossing : ℝ
axiom crossing_bar : (pm 0.5064 0.0071).mem crossing

theorem buffon_within_error_bar : (pm 0.5064 0.0071).mem (2 * (36 / 45) / Real.pi) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · show (0.5064 : ℝ) - 0.0071 ≤ _
    rw [le_div_iff₀ Real.pi_pos]; linarith
  · show _ ≤ (0.5064 : ℝ) + 0.0071
    rw [div_le_iff₀ Real.pi_pos]; linarith

theorem wolf_frequency : (2532 : ℝ) / 5000 = 0.5064 ∧ |1.6 * 5000 / 2532 - (3.1596 : ℝ)| < 0.0001 := by
  refine ⟨by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

/-- π = 2L N/(d hits) with L/d = 25/30 -/
theorem lazzarini : (2 * (25 / 30) * 3408 / 1808 : ℚ) = 355 / 113 := by norm_num

theorem buffon_integral : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t = 1 := by
  rw [integral_sin]; simp

theorem variance_of_mean (N s2 : ℝ) (hN : N ≠ 0) : (1 / N) ^ 2 * (N * s2) = s2 / N := by
  first | (field_simp; done) | (field_simp; ring1)

theorem e_bounds : (2.7182818283 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2.7182818286 := ⟨Real.exp_one_gt_d9, Real.exp_one_lt_d9⟩

theorem var_exp : |(Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 - 0.2420| < 0.0001 := by
  obtain ⟨a, b⟩ := e_bounds
  rw [abs_lt]; constructor <;> nlinarith

theorem antithetic : |((Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 + (Real.exp 1 - (Real.exp 1 - 1) ^ 2)) / 2 - 0.0039| < 0.0001 := by
  obtain ⟨a, b⟩ := e_bounds
  rw [abs_lt]; constructor <;> nlinarith

theorem antithetic_product (u : ℝ) : Real.exp u * Real.exp (1 - u) = Real.exp 1 := by
  rw [← Real.exp_add]; congr 1; ring

/-- Metropolis rule: the flow i → j equals the flow j → i -/
theorem detailed_balance (p q : ℝ) (hp : 0 < p) (hq : 0 < q) : p * min 1 (q / p) = q * min 1 (p / q) := by
  rcases le_total p q with h | h
  · rw [min_eq_left ((one_le_div hp).mpr h), min_eq_right ((div_le_one hq).mpr h), mul_div_cancel₀ _ hq.ne', mul_one]
  · rw [min_eq_right ((div_le_one hp).mpr h), min_eq_left ((one_le_div hq).mpr h), mul_div_cancel₀ _ hp.ne', mul_one]

def step (v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (v.2.1 / 4 + v.2.2 / 6, v.1 / 2 + v.2.1 / 4 + v.2.2 / 3, v.1 / 2 + v.2.1 / 2 + v.2.2 / 2)

theorem stationary : step (1 / 6, 1 / 3, 1 / 2) = (1 / 6, 1 / 3, 1 / 2) := by
  unfold step; norm_num

theorem two_steps : step (step (1, 0, 0)) = (5 / 24, 7 / 24, 1 / 2) := by
  unfold step; norm_num

theorem importance (f q : ℝ) (hq : q ≠ 0) : f / q * q = f := div_mul_cancel₀ f hq

theorem box_muller (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1) : Real.exp (-(Real.sqrt (-2 * Real.log u)) ^ 2 / 2) = u := by
  have : 0 ≤ -2 * Real.log u := by have := Real.log_nonpos h0.le h1; linarith
  rw [Real.sq_sqrt this]
  have e : -(-2 * Real.log u) / 2 = Real.log u := by ring
  rw [e, Real.exp_log h0]

theorem lcg_full_period : (Finset.range 16).image (fun n => (fun x => (5 * x + 3) % 16)^[n] 1) = Finset.range 16 := by decide

theorem break_even (d : ℝ) (hd : 0 < d) : 2 / d = 1 / 2 ↔ d = 4 := by
  rw [div_eq_div_iff hd.ne' two_ne_zero]; constructor <;> intro h <;> linarith

theorem sigma_pi : (1.642 : ℝ) ^ 2 < 16 * 0.7854 * (1 - 0.7854) ∧ 16 * 0.7854 * (1 - 0.7854) < (1.643 : ℝ) ^ 2 := by
  constructor <;> norm_num

end

end WikiPhysics.MonteCarloMain
