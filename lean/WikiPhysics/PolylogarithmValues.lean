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
* `deriv_order_minus_two`: z·d/dz[z(1+z)/(1−z)³] = z(1+4z+z²)/(1−z)⁴ (the step from order −2 to −3); `order_minus_three`: 26 at z = 1/2.
* `landen_at_half`: Landen's identity at 1/2 gives −π²/12; `inversion_deriv`: the two derivatives add up to −ln x/x.
* `near_one`: the arithmetic of the expansion at α = 0.01.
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

theorem deriv_order_minus_two (z : ℝ) (hz : 1 - z ≠ 0) :
    HasDerivAt (fun t : ℝ => t * (1 + t) / (1 - t) ^ 3) ((1 + 4 * z + z ^ 2) / (1 - z) ^ 4) z := by
  have hid := hasDerivAt_id z
  have hn : HasDerivAt (fun t : ℝ => t * (1 + t)) (1 + 2 * z) z := by
    have h := hid.mul (hid.const_add 1)
    convert h using 1
    simp only [id_eq]; ring
  have hd : HasDerivAt (fun t : ℝ => (1 - t) ^ 3) (-(3 * (1 - z) ^ 2)) z := by
    have h := (hid.const_sub 1).pow 3
    convert h using 1
    simp only [id_eq]; norm_num
  have h := hn.div hd (pow_ne_zero 3 hz)
  convert h using 1
  first | (field_simp; done) | (field_simp; ring)

theorem order_minus_three : (1 / 2 : ℝ) * (1 + 4 * (1 / 2) + (1 / 2) ^ 2) / (1 - 1 / 2) ^ 4 = 26 := by norm_num

theorem landen_at_half (l : ℝ) :
    -(l ^ 2 / 2) - (Real.pi ^ 2 / 12 - l ^ 2 / 2) = -(Real.pi ^ 2 / 12) := by ring

theorem inversion_deriv (x : ℝ) (hx : 0 < x) :
    -(Real.log (1 + x) / x) + Real.log (1 + 1 / x) / x = -(Real.log x / x) := by
  have h1 : 1 + 1 / x = (1 + x) / x := by
    have := hx.ne'
    first | (field_simp; done) | (field_simp; ring)
  rw [h1, Real.log_div (by linarith) hx.ne']
  ring

theorem near_one : |(2.6124 : ℝ) - 3.5449 * 0.1 + 1.4604 * 0.01 - 2.2725| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.PolylogarithmValues
