import WikiPhysics.Basic

/-!
# Bak–Sneppen model — threshold and the mean-field avalanche distribution

* "Experimental" axiom: the one-dimensional threshold from **numerical simulation**
  (Paczuski, Maslov and Bak 1996), f_c = 0.66702 ± 0.00008. It is a computer result, not a
  laboratory measurement, and no theory derives it: the file has no "within" theorem for it.
* `two_thirds_excluded`: the simple guess f_c = 2/3 lies outside the bar.
* `mean_field_excluded`: the random-neighbour (mean-field) value 1/3 lies far outside it.
* Mean field, exactly: with the minimum and one random site renewed (K = 2), the number of sites
  below λ performs n → n − 1 + Bin(2, λ); it is critical when 2λ = 1 (`mf_critical`).
  At λ = 1/2 the probability that an avalanche has size s is P(s) = C_s / 4^s (Catalan numbers):
  `aval_*` check P(1) … P(5) against the first-step recursion
  P(s+1) = ½ P(s) + ¼ Σ_{j=1}^{s-1} P(j) P(s−j), and `catalan_*` check C_s / 4^s.
* `mf_mean_size`: below threshold the mean avalanche size is 1/(1 − 2λ); at λ = 0.4 it is 5.
-/

namespace WikiPhysics.BakSneppen

def barFc : Bar := ⟨0.66702 - 0.00008, 0.66702 + 0.00008⟩
axiom fc : ℝ
axiom fc_simulated : barFc.mem fc

theorem two_thirds_excluded : ¬ barFc.mem (2 / 3) := by
  rintro ⟨h, -⟩; norm_num [barFc] at h

theorem mean_field_excluded : ¬ barFc.mem (1 / 3) := by
  rintro ⟨h, -⟩; norm_num [barFc] at h

theorem fc_above_two_thirds : (2 / 3 : ℝ) < fc := by
  obtain ⟨h, -⟩ := fc_simulated; norm_num [barFc] at h; linarith

/-- Mean drift of the number of sub-threshold sites, −1 + 2λ, vanishes at λ = 1/2. -/
theorem mf_critical : (-1 : ℚ) + 2 * (1 / 2) = 0 := by norm_num

def P : ℕ → ℚ
  | 1 => 1 / 4
  | 2 => 1 / 8
  | 3 => 5 / 64
  | 4 => 7 / 128
  | 5 => 21 / 512
  | _ => 0

theorem aval_2 : P 2 = 1 / 2 * P 1 := by norm_num [P]
theorem aval_3 : P 3 = 1 / 2 * P 2 + 1 / 4 * (P 1 * P 1) := by norm_num [P]
theorem aval_4 : P 4 = 1 / 2 * P 3 + 1 / 4 * (P 1 * P 2 + P 2 * P 1) := by norm_num [P]
theorem aval_5 : P 5 = 1 / 2 * P 4 + 1 / 4 * (P 1 * P 3 + P 2 * P 2 + P 3 * P 1) := by norm_num [P]

theorem catalan_vals : P 1 = 1 / 4 ^ 1 ∧ P 2 = 2 / 4 ^ 2 ∧ P 3 = 5 / 4 ^ 3 ∧
    P 4 = 14 / 4 ^ 4 ∧ P 5 = 42 / 4 ^ 5 := by norm_num [P]

theorem mf_mean_size : (1 : ℚ) / (1 - 2 * (2 / 5)) = 5 := by norm_num

end WikiPhysics.BakSneppen
