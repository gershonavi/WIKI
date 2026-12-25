import WikiPhysics.Basic

/-!
# Long-range order (סדר ארוך-טווח)

**No experimental axiom**: model results (Bragg–Williams, 1D Ising, the
Landau–Peierls argument) are checked.

* `order_param_perfect`, `order_param_random`: `S = (r_A − x_A)/(1 − x_A)` is 1 for
  `r_A = 1` and 0 for `r_A = x_A`;
* `bw_near_tc`: from `S = S/t − S³/(3t³)` with `S ≠ 0`, `t ≠ 0`:
  `S² = 3t²(1 − t)`;
* `domain_wall`: `2J − kT ln N < 0 ⟺ exp(2J/(kT)) < N` (for `kT > 0`, `N > 0`);
* `e_four`: `e⁴ ∈ (54.5, 54.7)` (the 55-spin example at `kT = J/2`).
-/

namespace WikiPhysics.LongRangeOrder

theorem order_param_perfect (x : ℝ) (hx : x ≠ 1) : (1 - x) / (1 - x) = 1 :=
  div_self (sub_ne_zero.mpr (Ne.symm hx))

theorem order_param_random (x : ℝ) : (x - x) / (1 - x) = 0 := by simp

theorem bw_near_tc (S t : ℝ) (hS : S ≠ 0) (ht : t ≠ 0)
    (h : S = S / t - S ^ 3 / (3 * t ^ 3)) : S ^ 2 = 3 * t ^ 2 * (1 - t) := by
  have h1 : S * (3 * t ^ 3 - 3 * t ^ 2 + S ^ 2) = 0 := by
    have e : S / t - S ^ 3 / (3 * t ^ 3) = S * (3 * t ^ 2 - S ^ 2) / (3 * t ^ 3) := by
      first | (field_simp; ring) | field_simp
    rw [e, eq_div_iff (by positivity)] at h
    linear_combination h
  rcases mul_eq_zero.mp h1 with h3 | h3
  · exact absurd h3 hS
  · linarith

theorem domain_wall (J kT N : ℝ) (hT : 0 < kT) (hN : 0 < N) :
    2 * J - kT * Real.log N < 0 ↔ Real.exp (2 * J / kT) < N := by
  rw [← Real.log_lt_log_iff (Real.exp_pos _) hN, Real.log_exp]
  constructor
  · intro h; rw [div_lt_iff₀ hT]; linarith
  · intro h; rw [div_lt_iff₀ hT] at h; linarith

theorem e_four : 54.5 < Real.exp 1 ^ 4 ∧ Real.exp 1 ^ 4 < 54.7 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have p1 : (2.7182818283 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by
    apply pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := by
    apply pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  constructor
  · have : (54.5 : ℝ) < 2.7182818283 ^ 4 := by norm_num
    linarith
  · have : (2.7182818286 : ℝ) ^ 4 < 54.7 := by norm_num
    linarith

end WikiPhysics.LongRangeOrder
