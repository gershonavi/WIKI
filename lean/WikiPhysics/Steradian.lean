import Mathlib

/-!
# Steradian — סטרדיאן

* `one_steradian_cone`: 2π(1 − cos θ) = 1 iff cos θ = 1 − 1/(2π); `cos_value`: this number is between 0.8408 and
  0.8409. `cap_height`: 2πr·h = r² gives h = r/(2π).
* `fraction`: 1/(4π) is between 0.0795 and 0.0796.
* `square_degree`: (180/π)² is between 3282.6 and 3283.1; `whole_sphere`: 4π(180/π)² = 129600/π, between
  41252 and 41255.
* `lamp`: 1000/(4π) is between 79.5 and 79.6; `radiant`: 10·4π is between 125.6 and 125.7.
No experimental axiom: everything follows from the definition of the unit.
-/

namespace WikiPhysics.Steradian

noncomputable section

open Real

lemma pi_lo : (3.1415 : ℝ) < π := by have := Real.pi_gt_d4; linarith
lemma pi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4

theorem one_steradian_cone (t : ℝ) : 2 * π * (1 - Real.cos t) = 1 ↔ Real.cos t = 1 - 1 / (2 * π) := by
  have h : (2 * π) ≠ 0 := by positivity
  constructor
  · intro e
    have : 1 - Real.cos t = 1 / (2 * π) := by rw [eq_div_iff h]; linarith
    linarith
  · intro e
    rw [e]
    have : 2 * π * (1 / (2 * π)) = 1 := by rw [mul_one_div, div_self h]
    linarith

theorem cos_value : 0.8408 < 1 - 1 / (2 * π) ∧ 1 - 1 / (2 * π) < 0.8409 := by
  have a := pi_lo
  have b := pi_hi
  have h1 : 1 / (2 * π) < 0.1592 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have h2 : 0.1591 < 1 / (2 * π) := by rw [lt_div_iff₀ (by linarith)]; linarith
  constructor <;> linarith

theorem cap_height (r h : ℝ) (hr : r ≠ 0) (e : 2 * π * r * h = r ^ 2) : h = r / (2 * π) := by
  have hp : (2 * π) ≠ 0 := by positivity
  rw [eq_div_iff hp]
  apply mul_left_cancel₀ hr
  linarith

theorem fraction : 0.0795 < 1 / (4 * π) ∧ 1 / (4 * π) < 0.0796 := by
  have a := pi_lo
  have b := pi_hi
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem square_degree : 3282.6 < (180 / π) ^ 2 ∧ (180 / π) ^ 2 < 3283.1 := by
  have a := pi_lo
  have b := pi_hi
  have q1 : (9.8690 : ℝ) < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  rw [div_pow]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem whole_sphere :
    4 * π * (180 / π) ^ 2 = 129600 / π ∧ 41252 < 129600 / π ∧ 129600 / π < 41255 := by
  have a := pi_lo
  have b := pi_hi
  have h : π ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, eq_div_iff h, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h)]; ring
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem lamp : 79.5 < 1000 / (4 * π) ∧ 1000 / (4 * π) < 79.6 := by
  have a := pi_lo
  have b := pi_hi
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem radiant : 125.6 < 10 * (4 * π) ∧ 10 * (4 * π) < 125.7 := by
  have a := pi_lo
  have b := pi_hi
  constructor <;> linarith

end

end WikiPhysics.Steradian
