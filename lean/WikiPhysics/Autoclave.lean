import WikiPhysics.Basic

/-!
# Autoclave — אוטוקלב

* `decay`: N₀e^{−kt} solves N′ = −kN; `d_value`: at t = ln 10 / k one tenth is left.
* `survivors_*`: 10⁶ spores with D = 1.5 min: one after 9 minutes, 10⁻⁴ after 15.
* `lethality_*`: 10^{1.3} is about 20 and 10^{−0.6} about 0.25 (stated through tenth and fifth powers).
* `steel`, `door`, `pulses`: worked numbers.

**Experimental axiom**: saturation pressure of water at 121 °C, 205 ± 4 kPa (steam-table value; the bar is OURS and covers the use of an
average latent heat and an ideal vapor). `steam_within_error_bar`: Clausius–Clapeyron from 100 °C falls in the bar.
`one_atmosphere_excluded`: boiling at 121 °C is impossible at normal pressure.

**Not checked:** D and z values (typical microbiological data), the figure's empirical vapor-pressure formula.
-/

namespace WikiPhysics.Autoclave

noncomputable section

theorem decay (N0 k t : ℝ) : HasDerivAt (fun s => N0 * Real.exp (-(k * s))) (-k * (N0 * Real.exp (-(k * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(k * s)) (-k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).neg
  have h2 := (h1.exp).const_mul N0
  convert h2 using 1
  ring

theorem d_value (N0 k : ℝ) (hk : k ≠ 0) : N0 * Real.exp (-(k * (Real.log 10 / k))) = N0 / 10 := by
  rw [mul_div_cancel₀ _ hk, Real.exp_neg, Real.exp_log (by norm_num)]
  rw [div_eq_mul_inv]

theorem survivors : (1e6 : ℝ) * (1 / 10) ^ 6 = 1 ∧ (1e6 : ℝ) * (1 / 10) ^ 10 = 1e-4 ∧ (9 / 1.5 : ℝ) = 6 ∧ (15 / 1.5 : ℝ) = 10 := by
  norm_num

/-- x = 10^{1.3} means x¹⁰ = 10¹³; y = 10^{−0.6} means y⁵ = 10⁻³ -/
theorem lethality : (19.9 : ℝ) ^ 10 < 10 ^ 13 ∧ (10 : ℝ) ^ 13 < 20 ^ 10 ∧ (0.251 : ℝ) ^ 5 < 1 / 10 ^ 3 ∧ (1 : ℝ) / 10 ^ 3 < 0.252 ^ 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem steel : (5 * 0.5 * 101 : ℝ) = 252.5 ∧ |252.5 / 2200 - (0.115 : ℝ)| < 0.001 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem door : |104000 * (3.14159 * 0.25 ^ 2) - (20420 : ℝ)| < 5 := by rw [abs_lt]; constructor <;> norm_num

theorem pulses : (1 / 2 : ℚ) ^ 5 = 1 / 32 := by norm_num

axiom p121 : ℝ
/-- kPa -/
axiom p121_bar : (pm 205 4).mem p121

def predicted : ℝ := 101.325 * Real.exp (2.23e6 / 461.5 * (1 / 373.15 - 1 / 394.15))

theorem steam_within_error_bar : (pm 205 4).mem predicted := by
  set x : ℝ := 2.23e6 / 461.5 * (1 / 373.15 - 1 / 394.15) with hx
  have x1 : (0.6898 : ℝ) < x := by rw [hx]; norm_num
  have x2 : x < (0.6901 : ℝ) := by rw [hx]; norm_num
  have q1 : (1.99 : ℝ) < Real.exp 0.6898 := by
    have h := Real.sum_le_exp_of_nonneg (x := 0.6898) (by norm_num) 6
    refine lt_of_lt_of_le ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have q2 : Real.exp 0.6901 < (2 : ℝ) := by
    have h : (0.6901 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    calc Real.exp 0.6901 < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr h
      _ = 2 := Real.exp_log (by norm_num)
  have r1 : (1.99 : ℝ) < Real.exp x := lt_trans q1 (Real.exp_lt_exp.mpr x1)
  have r2 : Real.exp x < 2 := lt_trans (Real.exp_lt_exp.mpr x2) q2
  have hp : predicted = 101.325 * Real.exp x := rfl
  constructor
  · show (205 - 4 : ℝ) ≤ predicted
    rw [hp]
    have h := mul_le_mul_of_nonneg_left r1.le (by norm_num : (0 : ℝ) ≤ 101.325)
    exact le_trans (by norm_num) h
  · show predicted ≤ (205 + 4 : ℝ)
    rw [hp]
    have h := mul_le_mul_of_nonneg_left r2.le (by norm_num : (0 : ℝ) ≤ 101.325)
    exact le_trans h (by norm_num)

theorem one_atmosphere_excluded : 101.325 < p121 := by
  obtain ⟨a, _⟩ := p121_bar
  have h : (101.325 : ℝ) < 205 - 4 := by norm_num
  exact lt_of_lt_of_le h a

end

end WikiPhysics.Autoclave
