import Mathlib

/-!
# Algebraic number — מספר אלגברי

* `sum_algebraic`, `product_algebraic`, `inverse_algebraic`: closure under the field operations; `algebraic_countable`: Cantor's theorem.
* `sqrt2_add_sqrt3_root`, `eigenvector`: √2 + √3 solves x⁴ − 10x² + 1 = 0, and the multiplication matrix of the article has it as eigenvalue.
* `sqrt2_add_cbrt2`: elimination for √2 + ∛2. `triple_angle`: 2cos θ solves x³ − 3x + 1 = 0 when cos 3θ = −1/2.
* `reciprocal_cubic`, `norm_three_plus_sqrt2`: the worked examples.
* `rational_integral_is_integer`: a rational algebraic integer is an integer; `sqrt2_irrational`.
* `liouville_transcendental`: Liouville numbers are transcendental; `liouville_constant`: in particular Σ 10^(−k!);
  `liouville_sqrt2`: the elementary bound 1/q² ≤ |p² − 2q²|/q² for √2.
* `two_square_roots`: √2 + √3 = √(5 + 2√6), proved exactly.

Pure mathematics, so no experimental axiom. **Not proved here:** Cantor's enumeration by height, Roth's theorem, the Lindemann–Weierstrass and
Gelfond–Schneider theorems, the Abel–Ruffini theorem.
-/

namespace WikiPhysics.AlgebraicNumberMain

theorem sum_algebraic (a b : ℂ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a + b) := ha.add hb

theorem product_algebraic (a b : ℂ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a * b) := ha.mul hb

theorem inverse_algebraic (a : ℂ) (ha : IsAlgebraic ℚ a) : IsAlgebraic ℚ a⁻¹ := ha.inv

theorem algebraic_countable : {x : ℂ | IsAlgebraic ℚ x}.Countable := Algebraic.countable ℚ ℂ

theorem sq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- a² = 2 and b² = 3 give a root of x⁴ − 10x² + 1 -/
theorem elimination (a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) : (a + b) ^ 4 - 10 * (a + b) ^ 2 + 1 = 0 := by
  have h1 : (a + b) ^ 2 - 5 = 2 * (a * b) := by linear_combination ha + hb
  have h2 : ((a + b) ^ 2 - 5) ^ 2 = 24 := by rw [h1]; linear_combination 4 * b ^ 2 * ha + 8 * hb
  linear_combination h2

theorem sqrt2_add_sqrt3_root : (Real.sqrt 2 + Real.sqrt 3) ^ 4 - 10 * (Real.sqrt 2 + Real.sqrt 3) ^ 2 + 1 = 0 :=
  elimination _ _ sq2 sq3

/-- the four rows of the multiplication matrix, applied to (1, a, b, ab) -/
theorem eigenvector (a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) :
    (a + b) * 1 = a + b ∧ (a + b) * a = 2 + a * b ∧ (a + b) * b = 3 + a * b ∧ (a + b) * (a * b) = 3 * a + 2 * b := by
  refine ⟨by ring, by linear_combination ha, by linear_combination hb, by linear_combination b * ha + a * hb⟩

theorem sqrt2_add_cbrt2 (a b x : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 3 = 2) (hx : x = a + b) :
    x ^ 6 - 6 * x ^ 4 - 4 * x ^ 3 + 12 * x ^ 2 - 24 * x - 4 = 0 := by
  have h1 : x ^ 3 + 6 * x - 2 = a * (3 * x ^ 2 + 2) := by
    have h0 : (x - a) ^ 3 = 2 := by rw [hx, ← hb]; ring
    linear_combination h0 + (a - 3 * x) * ha
  have h2 : (x ^ 3 + 6 * x - 2) ^ 2 = 2 * (3 * x ^ 2 + 2) ^ 2 := by
    rw [h1, mul_pow, ha]
  linear_combination h2

theorem triple_angle (t : ℝ) (h : Real.cos (3 * t) = -1 / 2) : (2 * Real.cos t) ^ 3 - 3 * (2 * Real.cos t) + 1 = 0 := by
  rw [Real.cos_three_mul] at h
  linear_combination 2 * h

theorem reciprocal_cubic (a : ℝ) (h : a ^ 3 = a + 1) : a * (a ^ 2 - 1) = 1 := by linear_combination h

theorem one_over_one_plus_sqrt2 : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by linear_combination sq2

theorem norm_three_plus_sqrt2 : (3 + Real.sqrt 2) * (3 - Real.sqrt 2) = 7 ∧ (3 + Real.sqrt 2) + (3 - Real.sqrt 2) = 6 ∧
    (3 + Real.sqrt 2) ^ 2 - 6 * (3 + Real.sqrt 2) + 7 = 0 := by
  refine ⟨by linear_combination -sq2, by ring, by linear_combination sq2⟩

theorem rational_integral_is_integer (q : ℚ) (h : IsIntegral ℤ q) : ∃ m : ℤ, q = m := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨m, by simpa using hm.symm⟩

theorem sqrt2_irrational : Irrational (Real.sqrt 2) := irrational_sqrt_two

theorem liouville_transcendental (x : ℝ) (h : Liouville x) : Transcendental ℤ x := h.transcendental

theorem liouville_constant : Transcendental ℤ (liouvilleNumber 10) := transcendental_liouvilleNumber (by norm_num)

/-- p² − 2q² is a non-zero integer, so it is at least 1 in absolute value -/
theorem liouville_sqrt2 (p q : ℤ) (h : p ^ 2 ≠ 2 * q ^ 2) : 1 ≤ |p ^ 2 - 2 * q ^ 2| :=
  Int.one_le_abs (sub_ne_zero.mpr h)

theorem example_17_12 : (17 : ℤ) ^ 2 - 2 * 12 ^ 2 = 1 := by norm_num

theorem two_square_roots : Real.sqrt 2 + Real.sqrt 3 = Real.sqrt (5 + 2 * Real.sqrt 6) := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h : (Real.sqrt 2 + Real.sqrt 3) ^ 2 = 5 + 2 * Real.sqrt 6 := by
    rw [h6]; linear_combination sq2 + sq3
  rw [← h, Real.sqrt_sq (by positivity)]

theorem class_number_example : (2 : ℤ) * 3 = 1 ^ 2 + 5 * 1 ^ 2 := by norm_num

end WikiPhysics.AlgebraicNumberMain
