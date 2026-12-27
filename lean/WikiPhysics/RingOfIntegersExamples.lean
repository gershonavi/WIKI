import Mathlib

/-!
# Ring of integers — חוג השלמים האלגבריים

* `golden_integral`: (1 + √5)/2 is a root of x² − x − 1; `sqrt2_add_sqrt3`: √2 + √3 is a root of x⁴ − 10x² + 1.
* `quadratic_mod_four`: if n is odd and 4 ∣ m² − d n² and 4 ∤ d, then d ≡ 1 (mod 4) (all residues are checked).
* `norm_not_two`, `norm_not_three`: a² + 5b² is never 2 or 3 for integers a, b.
* `six_two_ways`: 6 = 2·3 = (1 + w)(1 − w) in any commutative ring with w² = −5.
* `norm_multiplicative`: (a² + 5b²)(c² + 5d²) is the norm of the product.
* `discriminants`: the trace determinants 5 and 20 = 5·2²; `dedekind_poly_disc`: the discriminant of x³ − x² − 2x − 8 is
  −2012 = −4·503.
* `minkowski`: (2/π)√20 < 3.
* `gauss_split`: 5 = (2+i)(2−i), 2 = −i(1+i)²; `thirteen`; `seven`: 7 is not a sum of two squares.
* `pell_units`: solutions of x² − 2y² = ±1.

No experimental axiom: this is pure mathematics.
-/

namespace WikiPhysics.RingOfIntegersExamples

theorem golden_integral :
    ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 = 0 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4) * h

theorem sqrt2_add_sqrt3 (a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) :
    (a + b) ^ 4 - 10 * (a + b) ^ 2 + 1 = 0 := by
  have h1 : (a + b) ^ 2 - 5 = 2 * (a * b) := by linear_combination ha + hb
  have h2 : (a * b) ^ 2 = 6 := by rw [mul_pow, ha, hb]; norm_num
  have h3 : ((a + b) ^ 2 - 5) ^ 2 = 24 := by rw [h1, mul_pow, h2]; norm_num
  linear_combination h3

set_option maxRecDepth 20000 in
theorem quadratic_mod_four :
    ∀ m n d : ZMod 4, (n = 1 ∨ n = 3) → m ^ 2 - d * n ^ 2 = 0 → d ≠ 0 → d = 1 := by decide

theorem norm_not_two (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 2 := by
  intro h
  have hb : b = 0 := by
    by_contra hb
    have : 1 ≤ b ^ 2 := by
      have := sq_nonneg b
      have h2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      omega
    nlinarith [sq_nonneg a]
  subst hb
  have h1 : a < 2 := by nlinarith
  have h2 : -2 < a := by nlinarith
  interval_cases a <;> norm_num at h

theorem norm_not_three (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 3 := by
  intro h
  have hb : b = 0 := by
    by_contra hb
    have : 1 ≤ b ^ 2 := by
      have := sq_nonneg b
      have h2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      omega
    nlinarith [sq_nonneg a]
  subst hb
  have h1 : a < 2 := by nlinarith
  have h2 : -2 < a := by nlinarith
  interval_cases a <;> norm_num at h

theorem six_two_ways {R : Type*} [CommRing R] (w : R) (h : w ^ 2 = -5) :
    (1 + w) * (1 - w) = 6 ∧ (2 : R) * 3 = 6 := by
  constructor
  · linear_combination -h
  · norm_num

theorem norm_multiplicative (a b c d : ℤ) :
    (a ^ 2 + 5 * b ^ 2) * (c ^ 2 + 5 * d ^ 2) = (a * c - 5 * (b * d)) ^ 2 + 5 * (a * d + b * c) ^ 2 := by ring

theorem discriminants :
    (2 * 3 - 1 * 1 : ℤ) = 5 ∧ (2 * 10 - 0 * 0 : ℤ) = 20 ∧ (20 : ℤ) = 5 * 2 ^ 2 := by norm_num

/-- discriminant of x³ + bx² + cx + d: b²c² − 4c³ − 4b³d − 27d² + 18bcd -/
theorem dedekind_poly_disc :
    ((-1) ^ 2 * (-2) ^ 2 - 4 * (-2) ^ 3 - 4 * (-1) ^ 3 * (-8) - 27 * (-8) ^ 2 + 18 * (-1) * (-2) * (-8) : ℤ) = -2012 ∧
      (-2012 : ℤ) = -503 * 2 ^ 2 := by norm_num

theorem minkowski : 2 / Real.pi * Real.sqrt 20 < 3 := by
  have p1 := Real.pi_gt_d4
  have p0 := Real.pi_pos
  have s : Real.sqrt 20 < 4.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [div_mul_eq_mul_div, div_lt_iff₀ p0]
  linarith

theorem gauss_split :
    (2 + Complex.I) * (2 - Complex.I) = 5 ∧ -Complex.I * (1 + Complex.I) ^ 2 = 2 := by
  have h := Complex.I_sq
  constructor
  · linear_combination -h
  · linear_combination (-2 - Complex.I) * h

theorem thirteen : (13 : ℤ) = 2 ^ 2 + 3 ^ 2 := by norm_num

set_option maxRecDepth 20000 in
theorem seven : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 7 := by decide

theorem pell_units :
    (1 ^ 2 - 2 * 1 ^ 2 : ℤ) = -1 ∧ (3 ^ 2 - 2 * 2 ^ 2 : ℤ) = 1 ∧ (7 ^ 2 - 2 * 5 ^ 2 : ℤ) = -1 ∧
      (17 ^ 2 - 2 * 12 ^ 2 : ℤ) = 1 := by norm_num

end WikiPhysics.RingOfIntegersExamples
