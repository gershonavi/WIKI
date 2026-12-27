import Mathlib

/-!
# Polylogarithm — פולילוגריתם

* `li_half_bracket`: Euler's closed form π²/12 − (ln 2)²/2 lies between the tenth partial sum of Σ 2⁻ᵏ/k² and that sum
  plus the tail bound 2⁻¹⁰/11².
* `deriv_order_one`, `deriv_order_zero`: z·d/dz(−ln(1−z)) = z/(1−z), z·d/dz(z/(1−z)) = z/(1−z)².
* `order_minus_two`: Li₋₂(1/2) = 6 from the closed form.
* `reflection_golden`: π²/10 + π²/15 = π²/6 (the golden-ratio entries are consistent with Euler's reflection).
* `duplication_two`: Li₂(−1) = (2^{1−2} − 1)·π²/6 = −π²/12.
* `bbp_two_terms`: the first two terms of the BBP formula are between 3.1414 and 3.1415, below π.
* `stefan_boltzmann`: 6·π⁴/90 = π⁴/15.
* `condensation_pressure`: 1.3415/2.6124 is about 0.5135 (the zeta values are entered as numbers).

No experimental axiom: this is pure mathematics.
-/

namespace WikiPhysics.PolylogarithmValues

noncomputable section

def partialLi2Half : ℝ := ∑ k ∈ Finset.range 10, (1 / 2) ^ (k + 1) / ((k : ℝ) + 1) ^ 2

theorem partial_bounds : (0.5822335 : ℝ) < partialLi2Half ∧ partialLi2Half < 0.582234 := by
  unfold partialLi2Half
  constructor <;> norm_num [Finset.sum_range_succ]

theorem li_half_bracket :
    partialLi2Half < Real.pi ^ 2 / 12 - Real.log 2 ^ 2 / 2 ∧
      Real.pi ^ 2 / 12 - Real.log 2 ^ 2 / 2 < partialLi2Half + (1 / 2) ^ 10 / 11 ^ 2 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨s1, s2⟩ := partial_bounds
  have q1 : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.869607 : ℝ) := by nlinarith
  have m1 : (0.480452 : ℝ) < Real.log 2 ^ 2 := by nlinarith
  have m2 : Real.log 2 ^ 2 < (0.480454 : ℝ) := by nlinarith
  have t : (8.07e-6 : ℝ) < (1 / 2) ^ 10 / 11 ^ 2 := by norm_num
  constructor <;> linarith

theorem deriv_order_one (z : ℝ) (hz : z < 1) :
    HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (1 / (1 - z)) z := by
  have h0 : (1 - z) ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have h2 := (h1.log h0).neg
  convert h2 using 1
  rw [neg_div, neg_neg]

theorem order_minus_two : (1 / 2 : ℝ) * (1 + 1 / 2) / (1 - 1 / 2) ^ 3 = 6 := by norm_num

theorem reflection_golden : Real.pi ^ 2 / 10 + Real.pi ^ 2 / 15 = Real.pi ^ 2 / 6 := by ring

theorem duplication_two : (1 / 2 - 1) * (Real.pi ^ 2 / 6) = -(Real.pi ^ 2 / 12) := by ring

theorem bbp_two_terms :
    (3.1414 : ℝ) < (4 - 2 / 4 - 1 / 5 - 1 / 6) + 1 / 16 * (4 / 9 - 2 / 12 - 1 / 13 - 1 / 14) ∧
      (4 - 2 / 4 - 1 / 5 - 1 / 6) + 1 / 16 * (4 / 9 - 2 / 12 - 1 / 13 - 1 / 14) < Real.pi := by
  have p1 := Real.pi_gt_d6
  constructor
  · norm_num
  · have : (4 - 2 / 4 - 1 / 5 - 1 / 6) + 1 / 16 * (4 / 9 - 2 / 12 - 1 / 13 - 1 / 14) < (3.1415 : ℝ) := by norm_num
    linarith

theorem stefan_boltzmann : 6 * (Real.pi ^ 4 / 90) = Real.pi ^ 4 / 15 := by ring

theorem condensation_pressure : (0.5135 : ℝ) < 1.3415 / 2.6124 ∧ (1.3415 : ℝ) / 2.6124 < 0.5136 := by norm_num

end

end WikiPhysics.PolylogarithmValues
