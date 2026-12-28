import Mathlib

/-!
# Pell's equation — משוואת פל

* `existence`: for positive D that is not a square there is a solution with y ≠ 0 (Mathlib's proof, the pigeonhole argument of the article).
* `square_case`: for D = m² only y = 0 is possible when m ≠ 0.
* `brahmagupta`: the composition identity; `next_solution`: (x, y) ↦ (3x + 4y, 2x + 3y) for D = 2; `power_two`.
* `inverse_solution`: the inverse of x + y√D is x − y√D.
* `table`: the fundamental solutions listed in the article solve the equation; `sixty_one` and `sixty_one_steps`; `six_power`: the general formula from norm −4.
* `convergents_seven`, `thirteen`, `fourteen`, `quotient_seven`. `minus_one_necessary`: x² − D y² = −1 has no solution when 3 ∣ D.
* `triangular_square`, `norm_seven`, `rational_parametrisation`, `archimedes`, `chebyshev_two`, `composite_neighbours`.

Pure mathematics, so no experimental axiom. **Not proved here:** minimality of the listed solutions, the continued fraction criterion, the case D = 34, the cattle problem.
-/

namespace WikiPhysics.PellEquationMain

theorem existence (D : ℤ) (h0 : 0 < D) (hD : ¬IsSquare D) : ∃ x y : ℤ, x ^ 2 - D * y ^ 2 = 1 ∧ y ≠ 0 :=
  Pell.exists_of_not_isSquare h0 hD

theorem square_case (m x y : ℤ) (hm : m ≠ 0) (h : x ^ 2 - m ^ 2 * y ^ 2 = 1) : y = 0 := by
  have h1 : (x - m * y) * (x + m * y) = 1 := by linear_combination h
  have h2 : m * y = 0 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hm
  · exact h3

theorem brahmagupta (a b c d D : ℤ) : (a ^ 2 - D * b ^ 2) * (c ^ 2 - D * d ^ 2) = (a * c + D * b * d) ^ 2 - D * (a * d + b * c) ^ 2 := by ring

theorem next_solution (x y : ℤ) (h : x ^ 2 - 2 * y ^ 2 = 1) : (3 * x + 4 * y) ^ 2 - 2 * (2 * x + 3 * y) ^ 2 = 1 := by linear_combination h

theorem power_two : (3 * 3 + 4 * 2, 2 * 3 + 3 * 2) = (17, 12) ∧ (3 * 17 + 4 * 12, 2 * 17 + 3 * 12) = (99, 70) ∧
    (3 * 99 + 4 * 70, 2 * 99 + 3 * 70) = (577, 408) ∧ (3 * 577 + 4 * 408, 2 * 577 + 3 * 408) = (3363, 2378) := by decide

/-- s stands for √D -/
theorem inverse_solution (x y D s : ℝ) (hs : s ^ 2 = D) (h : x ^ 2 - D * y ^ 2 = 1) : (x + y * s) * (x - y * s) = 1 := by
  linear_combination h - y ^ 2 * hs

theorem table : (2 : ℤ) ^ 2 - 3 * 1 ^ 2 = 1 ∧ (9 : ℤ) ^ 2 - 5 * 4 ^ 2 = 1 ∧ (5 : ℤ) ^ 2 - 6 * 2 ^ 2 = 1 ∧ (8 : ℤ) ^ 2 - 7 * 3 ^ 2 = 1 ∧ (3 : ℤ) ^ 2 - 8 * 1 ^ 2 = 1 ∧
    (19 : ℤ) ^ 2 - 10 * 6 ^ 2 = 1 ∧ (649 : ℤ) ^ 2 - 13 * 180 ^ 2 = 1 ∧ (15 : ℤ) ^ 2 - 14 * 4 ^ 2 = 1 ∧ (9801 : ℤ) ^ 2 - 29 * 1820 ^ 2 = 1 ∧
    (31 : ℤ) ^ 2 - 60 * 4 ^ 2 = 1 := by norm_num

theorem sixty_one : (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1 := by norm_num

theorem sixty_one_steps : (8 : ℤ) ^ 2 - 61 * 1 ^ 2 = 3 ∧ (7 : ℤ) ^ 2 - 61 * 1 ^ 2 = -12 ∧ (8 * 7 + 61 * 1 * 1 : ℤ) = 3 * 39 ∧ (8 * 1 + 1 * 7 : ℤ) = 3 * 5 ∧
    (39 : ℤ) ^ 2 - 61 * 5 ^ 2 = -4 ∧ (1523 : ℤ) * (1522 * 1524 - 2) = 2 * 1766319049 ∧ (39 * 5 : ℤ) * (1522 * 1524) = 2 * 226153980 := by norm_num

/-- Brahmagupta's formula for norm −4, over ℚ -/
theorem six_power (a b D : ℚ) (h : a ^ 2 - D * b ^ 2 = -4) :
    ((a ^ 2 + 2) * ((a ^ 2 + 1) * (a ^ 2 + 3) - 2) / 2) ^ 2 - D * (a * b * (a ^ 2 + 1) * (a ^ 2 + 3) / 2) ^ 2 = 1 := by
  have h1 : D * b ^ 2 = a ^ 2 + 4 := by linarith
  have h2 : D * (a * b * (a ^ 2 + 1) * (a ^ 2 + 3) / 2) ^ 2 = (D * b ^ 2) * (a * (a ^ 2 + 1) * (a ^ 2 + 3) / 2) ^ 2 := by ring
  rw [h2, h1]
  ring

theorem convergents_seven : (2 : ℤ) ^ 2 - 7 * 1 ^ 2 = -3 ∧ (3 : ℤ) ^ 2 - 7 * 1 ^ 2 = 2 ∧ (5 : ℤ) ^ 2 - 7 * 2 ^ 2 = -3 ∧ (37 : ℤ) ^ 2 - 7 * 14 ^ 2 = -3 := by norm_num

theorem quotient_seven : (45 : ℤ) ^ 2 - 7 * 17 ^ 2 = 2 ∧ (45 * 3 - 7 * 17 * 1 : ℤ) = 2 * 8 ∧ (17 * 3 - 45 * 1 : ℤ) = 2 * 3 := by norm_num

theorem fourteen : (3 : ℤ) ^ 2 - 14 * 1 ^ 2 = -5 ∧ (4 : ℤ) ^ 2 - 14 * 1 ^ 2 = 2 ∧ (11 : ℤ) ^ 2 - 14 * 3 ^ 2 = -5 ∧
    ((14 - 3 ^ 2) / 1, (14 - 2 ^ 2) / 5, (14 - 2 ^ 2) / 2, (14 - 3 ^ 2) / 5) = ((5 : ℤ), (2 : ℤ), (5 : ℤ), (1 : ℤ)) := by norm_num

theorem thirteen : (18 : ℤ) ^ 2 - 13 * 5 ^ 2 = -1 ∧ (18 ^ 2 + 13 * 5 ^ 2 : ℤ) = 649 ∧ (2 * 18 * 5 : ℤ) = 180 := by norm_num

/-- if 3 ∣ D there is no solution of x² − D y² = −1 -/
theorem minus_one_necessary (x y k : ℤ) : x ^ 2 - 3 * k * y ^ 2 ≠ -1 := by
  intro h
  have h1 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have h2 : x ^ 2 = 3 * (k * y ^ 2) - 1 := by linarith
  have h3 : x ^ 2 % 3 = 2 := by omega
  rcases h1 with h4 | h4 | h4 <;> simp [pow_two, Int.mul_emod, h4] at h3

theorem norm_seven : (13 : ℤ) ^ 2 - 2 * 9 ^ 2 = 7 ∧ (5 : ℤ) ^ 2 - 2 * 3 ^ 2 = 7 ∧ (3 * 3 + 2 * 1 * 2 : ℤ) = 13 ∧ (3 * 2 + 1 * 3 : ℤ) = 9 ∧ (3 * 3 - 2 * 1 * 2 : ℤ) = 5 := by norm_num

theorem triangular_square (m n : ℤ) (h : m * (m + 1) = 2 * n ^ 2) : (2 * m + 1) ^ 2 - 8 * n ^ 2 = 1 := by linear_combination 4 * h

theorem triangular_examples : (8 * 9 : ℤ) = 2 * 6 ^ 2 ∧ (49 * 50 : ℤ) = 2 * 35 ^ 2 := by norm_num

theorem rational_parametrisation (D t : ℚ) (h : 1 - D * t ^ 2 ≠ 0) : ((1 + D * t ^ 2) / (1 - D * t ^ 2)) ^ 2 - D * (2 * t / (1 - D * t ^ 2)) ^ 2 = 1 := by
  field_simp
  ring

theorem rational_example : (125 : ℤ) ^ 2 - 61 * 16 ^ 2 = 3 ^ 2 := by norm_num

theorem archimedes : (1351 : ℤ) ^ 2 - 3 * 780 ^ 2 = 1 := by norm_num

theorem composite_neighbours : 2 * 3 ^ 7 = 4374 ∧ 5 ^ 4 * 7 = 4375 := by norm_num

theorem chebyshev_two (x y D : ℤ) (h : x ^ 2 - D * y ^ 2 = 1) : x ^ 2 + D * y ^ 2 = 2 * x ^ 2 - 1 := by linarith

end WikiPhysics.PellEquationMain
