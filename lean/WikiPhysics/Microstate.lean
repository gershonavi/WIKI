import WikiPhysics.Basic

/-!
# Microstate (מיקרו-מצב)

* **Measured value (axiom; the bar is ours, value from memory).** The residual entropy of
  ordinary ice at absolute zero, obtained by Giauque and Stout (1936) by comparing the
  calorimetric entropy of water vapour with its spectroscopic entropy:
  about `0.82 ± 0.05 cal/(K mol)`, i.e. `3.43 ± 0.21 J/(K mol)`. It is an axiom in the
  interval `[3.22, 3.64] J/(K mol)`. The value and its bar are quoted from memory and the bar
  is **ours**.
* **Theory vs experiment.** Pauling's count of the microstates of ice (each molecule
  contributes a factor `3/2`) gives `S₀ = R ln(3/2)`. `pauling_within_error_bar` proves
  `3.22 ≤ R ln(3/2) ≤ 3.64`, using only `(3/2)¹² > 2⁷`, `(3/2)⁵ < 2³` and Mathlib's bounds on
  `ln 2`; in fact `R ln(3/2) ≈ 3.371 J/(K mol)`.
* **Exact results.**
  - `gibbs_uniform`: with `Ω` equally likely microstates the Gibbs entropy
    `−Σ p ln p` equals `ln Ω`.
  - `dU_split`: for two levels, `Σ (p + dp)(E + dE) − Σ p E = Σ E dp + Σ p dE + Σ dp dE`
    (heat term, work term and a second-order term).
* **Counting.** The binomial multiplicities `1, 4, 6, 4, 1` of four spins and their sum `16`;
  the Einstein-solid table of the article (`28, 63, 90, 100, 90, 63, 28`, sum `462 = C(11, 6)`);
  `C(5, 3) = 10` states of three oscillators with three quanta; the molar entropy of argon
  in units of `R` (`154.8 / R ≈ 18.62`).
* **Not checked.** The Sackur–Tetrode value for argon, the Stirling estimates for `N = 100`
  and the figure are not formalised.
-/

namespace WikiPhysics.Microstate
open WikiPhysics

noncomputable section

/-! ## Counting microstates -/

theorem four_spins : (Nat.choose 4 0, Nat.choose 4 1, Nat.choose 4 2, Nat.choose 4 3, Nat.choose 4 4)
    = (1, 4, 6, 4, 1) := by decide

theorem four_spins_total : (Finset.range 5).sum (fun k => Nat.choose 4 k) = 16 := by decide

/-- Three oscillators sharing three quanta: `C(3 + 3 − 1, 3) = 10` microstates. -/
theorem einstein_small : Nat.choose 5 3 = 10 := by decide

/-- Multiplicity of an Einstein solid with three oscillators and `q` quanta: `C(q + 2, q)`. -/
theorem einstein_table :
    (Nat.choose 2 0 * Nat.choose 8 6, Nat.choose 3 1 * Nat.choose 7 5, Nat.choose 4 2 * Nat.choose 6 4,
      Nat.choose 5 3 * Nat.choose 5 3) = (28, 63, 90, 100) := by decide

theorem einstein_total : 28 + 63 + 90 + 100 + 90 + 63 + 28 = Nat.choose 11 6 := by decide

/-! ## Entropy -/

/-- Equal probabilities `1/Ω`: `−Ω · (1/Ω) ln(1/Ω) = ln Ω`. -/
theorem gibbs_uniform (Ω : ℝ) (hΩ : 0 < Ω) :
    -(Ω * ((1 / Ω) * Real.log (1 / Ω))) = Real.log Ω := by
  rw [one_div, Real.log_inv]
  have : Ω ≠ 0 := ne_of_gt hΩ
  field_simp

/-- Change of `U = Σ pᵢ Eᵢ` for two levels. -/
theorem dU_split (p1 p2 E1 E2 dp1 dp2 dE1 dE2 : ℝ) :
    ((p1 + dp1) * (E1 + dE1) + (p2 + dp2) * (E2 + dE2)) - (p1 * E1 + p2 * E2)
      = (E1 * dp1 + E2 * dp2) + (p1 * dE1 + p2 * dE2) + (dp1 * dE1 + dp2 * dE2) := by ring

/-- Molar entropy of argon, 154.8 J/(K mol), is about 18.62 R: about 18.62 `k_B` per atom. -/
theorem argon_in_R : 18.61 < (154.8 : ℝ) / R ∧ (154.8 : ℝ) / R < 18.63 := by
  unfold R kB NA
  constructor <;> rw [div_eq_mul_inv] <;> norm_num

/-! ## Residual entropy of ice -/

lemma log_three_halves_gt : 7 * Real.log 2 / 12 < Real.log (3 / 2) := by
  have h : (2 : ℝ) ^ 7 < (3 / 2) ^ 12 := by norm_num
  have := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

lemma log_three_halves_lt : Real.log (3 / 2) < 3 * Real.log 2 / 5 := by
  have h : ((3 : ℝ) / 2) ^ 5 < 2 ^ 3 := by norm_num
  have := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

/-- Pauling's prediction, J/(K mol). -/
def paulingS : ℝ := R * Real.log (3 / 2)

/-- Residual entropy of ice (Giauque and Stout 1936), J/(K mol). -/
axiom S_ice : ℝ
/-- Our bar: `3.43 ± 0.21 J/(K mol)` (from `0.82 ± 0.05 cal/(K mol)`, quoted from memory). -/
axiom S_ice_bar : 3.22 ≤ S_ice ∧ S_ice ≤ 3.64

theorem R_bounds : (8.31 : ℝ) < R ∧ R < 8.32 := by
  unfold R kB NA; constructor <;> norm_num

theorem pauling_within_error_bar : 3.22 ≤ paulingS ∧ paulingS ≤ 3.64 := by
  have l1 := log_three_halves_gt
  have l2 := log_three_halves_lt
  have t1 := Real.log_two_gt_d9
  have t2 := Real.log_two_lt_d9
  have hR := R_bounds
  have hL1 : (0.4043 : ℝ) < Real.log (3 / 2) := by linarith
  have hL2 : Real.log (3 / 2) < (0.416 : ℝ) := by linarith
  unfold paulingS
  constructor
  · have := mul_lt_mul'' hR.1 hL1 (by norm_num) (by norm_num)
    linarith
  · have := mul_lt_mul'' hR.2 hL2 (by linarith) (by linarith)
    linarith

/-- Both the axiom and the prediction lie in the same bar, so they differ by at most 0.42. -/
theorem pauling_vs_measured : |paulingS - S_ice| ≤ 0.42 := by
  have a := pauling_within_error_bar
  have b := S_ice_bar
  rw [abs_le]; constructor <;> linarith

end

end WikiPhysics.Microstate
