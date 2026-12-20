import WikiPhysics.Basic

/-!
# History of entropy — Pauling's residual entropy of ice

* Experimental axiom: residual entropy of ice, 0.82 ± 0.05 cal/(mol K) (Giauque & Stout 1936, calorimetric
  minus spectroscopic entropy).
* Theory: Pauling's count (3/2)^N gives R ln(3/2), R = 1.98720 cal/(mol K). The logarithm is bounded with
  powers of two: 1.5¹² > 2⁷ and 1.5⁵ < 2³, so 7/12 ln 2 < ln 1.5 < 3/5 ln 2, and ln 2 is taken from Mathlib.
* Excluded: perfect order (0), free protons R ln 4, and R ln 2.
* Worked numbers: Carnot efficiencies, Clausius's ΔS for 1000 J from 400 K to 300 K, R ln 2 for free expansion.
-/

namespace WikiPhysics.HistoryOfEntropy

axiom Sres : ℝ
axiom Sres_measured : (pm 0.82 0.05).mem Sres

lemma log15_bounds : 7 / 12 * Real.log 2 < Real.log 1.5 ∧ Real.log 1.5 < 3 / 5 * Real.log 2 := by
  have h1 := Real.log_lt_log (show (0:ℝ) < 2 ^ 7 by norm_num) (show (2:ℝ) ^ 7 < 1.5 ^ 12 by norm_num)
  have h2 := Real.log_lt_log (show (0:ℝ) < 1.5 ^ 5 by norm_num) (show (1.5:ℝ) ^ 5 < 2 ^ 3 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

theorem pauling_within_error_bar : (pm 0.82 0.05).mem (1.98720 * Real.log 1.5) := by
  obtain ⟨l1, l2⟩ := log15_bounds
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor
  · change (0.82:ℝ) - 0.05 ≤ _; nlinarith
  · change _ ≤ (0.82:ℝ) + 0.05; nlinarith

/-- Pauling's value and the measurement differ by less than 0.07 cal/(mol K). -/
theorem pauling_agreement : |Sres - 1.98720 * Real.log 1.5| < 0.07 := by
  obtain ⟨l1, l2⟩ := log15_bounds
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  obtain ⟨h1, h2⟩ := Sres_measured
  change (0.82:ℝ) - 0.05 ≤ Sres at h1
  change Sres ≤ (0.82:ℝ) + 0.05 at h2
  rw [abs_lt]; constructor <;> nlinarith

theorem perfect_order_excluded : ¬ (pm 0.82 0.05).mem (0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem free_protons_excluded : ¬ (pm 0.82 0.05).mem (1.98720 * Real.log 4) := by
  have a := Real.log_two_gt_d9
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rintro ⟨_, h⟩
  change _ ≤ (0.82:ℝ) + 0.05 at h
  rw [e] at h; nlinarith

theorem half_excluded : ¬ (pm 0.82 0.05).mem (1.98720 * Real.log 2) := by
  have a := Real.log_two_gt_d9
  rintro ⟨_, h⟩
  change _ ≤ (0.82:ℝ) + 0.05 at h
  nlinarith

/-- Carnot: 1 − 293/373 ∈ (0.214, 0.215) and 1 − 293/573 ∈ (0.488, 0.489). -/
theorem carnot : (0.214 : ℝ) < 1 - 293 / 373 ∧ (1 - 293 / 373 : ℝ) < 0.215 ∧
    (0.488 : ℝ) < 1 - 293 / 573 ∧ (1 - 293 / 573 : ℝ) < 0.489 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Clausius: 1000 (1/300 − 1/400) = 5/6 J/K > 0. -/
theorem clausius : (1000 : ℝ) * (1 / 300 - 1 / 400) = 5 / 6 := by norm_num

/-- Free expansion of one mole: R ln 2 between 5.763 and 5.764 J/K. -/
theorem free_expansion : (5.763 : ℝ) < 8.314462618 * Real.log 2 ∧ 8.314462618 * Real.log 2 < (5.764 : ℝ) := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor <;> nlinarith

end WikiPhysics.HistoryOfEntropy
