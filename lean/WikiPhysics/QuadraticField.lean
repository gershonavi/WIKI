import Mathlib

/-!
# Quadratic field — שדה ריבועי

* `norm_mul'`: N(a + b√d) = a² − d b² is multiplicative; `inverse_example`: 1/(3+√2) = 3/7 − √2/7.
* `disc_sqrt`, `disc_half`: (σω − ω)² = 4d or d for the two integral bases.
* `golden_split_11`, `golden_inert_7`, `golden_ramified_5`: roots of x² − x − 1 modulo 11, 7 and 5.
* `two_split`, `two_inert`: the case p = 2.
* `no_norm_two`: a² + 5b² ≠ 2, so the ideal over 2 in ℤ[√−5] is not principal; `no_norm_ten`: x² − 10y² ∉ {±2, ±3}.
* `norm23_*`: values of x² + xy + 6y² used for h(−23) = 3.
* `minkowski_*`: numerical Minkowski bounds; `class_sum_23`: the finite class number sum for −23 gives 3.
* `gauss_sum_5`: (ζ − ζ² − ζ³ + ζ⁴)² = 5.

Pure mathematics, so no experimental axiom. **Not proved here:** Minkowski's bound itself, the Dedekind–Kummer theorem,
the class number formula, and the class numbers in the table; only the arithmetic of the worked examples is checked.
-/

namespace WikiPhysics.QuadraticField

noncomputable section

open Real

theorem norm_mul' (a b c e d : ℚ) :
    (a * c + d * b * e) ^ 2 - d * (a * e + b * c) ^ 2 = (a ^ 2 - d * b ^ 2) * (c ^ 2 - d * e ^ 2) := by ring

theorem inverse_example : (3 + Real.sqrt 2) * (3 / 7 - Real.sqrt 2 / 7) = 1 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-1 / 7) * h

theorem disc_sqrt (s d : ℂ) (h : s ^ 2 = d) : (-s - s) ^ 2 = 4 * d := by
  linear_combination 4 * h

theorem disc_half (s d : ℂ) (h : s ^ 2 = d) : ((1 - s) / 2 - (1 + s) / 2) ^ 2 = d := by
  linear_combination h

theorem golden_split_11 : ∀ x : ZMod 11, x ^ 2 - x - 1 = 0 ↔ x = 4 ∨ x = 8 := by decide

theorem golden_inert_7 : ∀ x : ZMod 7, x ^ 2 - x - 1 ≠ 0 := by decide

theorem golden_ramified_5 : ∀ x : ZMod 5, x ^ 2 - x - 1 = (x - 3) ^ 2 := by decide

theorem two_split : ∀ x : ZMod 2, x ^ 2 - x = 0 := by decide

theorem two_inert : ∀ x : ZMod 2, x ^ 2 - x + 1 ≠ 0 := by decide

theorem eleven : (4 + Real.sqrt 5) * (4 - Real.sqrt 5) = 11 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination -h

theorem sq_mod5 (a k r : ℤ) (h : a ^ 2 = 5 * k + r) : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 4 := by
  have h1 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have h2 : r % 5 = (a ^ 2) % 5 := by omega
  rw [h2]
  rcases h1 with h1 | h1 | h1 | h1 | h1 <;> simp [pow_two, Int.mul_emod, h1]

theorem no_norm_two (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 2 := by
  intro h
  have := sq_mod5 a (-b ^ 2) 2 (by linarith)
  omega

theorem no_norm_ten (x y : ℤ) :
    x ^ 2 - 10 * y ^ 2 ≠ 2 ∧ x ^ 2 - 10 * y ^ 2 ≠ -2 ∧ x ^ 2 - 10 * y ^ 2 ≠ 3 ∧ x ^ 2 - 10 * y ^ 2 ≠ -3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · have := sq_mod5 x (2 * y ^ 2) 2 (by linarith)
    omega
  · have := sq_mod5 x (2 * y ^ 2) (-2) (by linarith)
    omega
  · have := sq_mod5 x (2 * y ^ 2) 3 (by linarith)
    omega
  · have := sq_mod5 x (2 * y ^ 2) (-3) (by linarith)
    omega

theorem norm23_no_two (x y : ℤ) : x ^ 2 + x * y + 6 * y ^ 2 ≠ 2 := by
  intro h
  have h4 : (2 * x + y) ^ 2 + 23 * y ^ 2 = 8 := by linarith
  have hy : y = 0 := by
    by_contra hy
    have : 1 ≤ y ^ 2 := by
      have := Int.one_le_abs hy
      nlinarith [sq_abs y]
    nlinarith [sq_nonneg (2 * x + y)]
  subst hy
  have h5 : x ^ 2 = 2 := by linarith
  have hu : x < 2 := by nlinarith
  have hl : -2 < x := by nlinarith
  interval_cases x <;> omega

theorem norm23_values : (1 : ℤ) ^ 2 + 1 * 1 + 6 * 1 ^ 2 = 8 ∧ (0 : ℤ) ^ 2 + 0 * 1 + 6 * 1 ^ 2 = 6 := by norm_num

theorem minkowski_20 : (2 / π) ^ 2 * 20 < 3 ^ 2 ∧ (2 : ℝ) ^ 2 < (2 / π) ^ 2 * 20 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < π := Real.pi_pos
  have e : (2 / π) ^ 2 * 20 = 80 / π ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [e]
  constructor
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · rw [lt_div_iff₀ (by positivity)]; nlinarith

theorem minkowski_23 : (2 / π) ^ 2 * 23 < 5 ^ 2 := by
  have h1 := Real.pi_gt_d4
  have hp : 0 < π := Real.pi_pos
  have e : (2 / π) ^ 2 * 23 = 92 / π ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [e, div_lt_iff₀ (by positivity)]; nlinarith

theorem minkowski_40 : ((1 : ℝ) / 2) ^ 2 * 40 < 4 ^ 2 := by norm_num

/-- squares modulo 23 and the finite class number sum -/
theorem squares_23 : ((Finset.range 23).filter (fun a => a ≠ 0 ∧ ∃ x ∈ Finset.range 23, x * x % 23 = a))
    = {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} := by decide +kernel

theorem class_sum_23 : (1 + 2 + 3 + 4 + 6 + 8 + 9 + 12 + 13 + 16 + 18 : ℤ) = 92 ∧ (253 : ℤ) - 92 = 161 ∧
    -((92 : ℚ) - 161) / 23 = 3 := by norm_num

theorem gauss_sum_5 (z : ℂ) (h : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    (z - z ^ 2 - z ^ 3 + z ^ 4) ^ 2 = 5 := by
  linear_combination (z ^ 4 - 3 * z ^ 3 + z ^ 2 + 5 * z - 5) * h

theorem pell_example : (17 : ℤ) ^ 2 - 2 * 12 ^ 2 = 1 ∧ (7 : ℤ) ^ 2 - 2 * 5 ^ 2 = -1 := by norm_num

theorem forms : (3 : ℤ) ^ 2 + 5 * 2 ^ 2 = 29 ∧ (2 : ℤ) * 1 + 2 * 1 * 1 + 3 * 1 = 7 ∧ (2 : ℤ) ^ 2 - 4 * 2 * 3 = -20 := by
  norm_num

end

end WikiPhysics.QuadraticField
