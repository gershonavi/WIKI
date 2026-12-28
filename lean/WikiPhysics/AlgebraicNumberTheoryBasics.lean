import Mathlib

/-!
# Algebraic number theory — תורת המספרים האלגברית

* `two_squares_iff`: an odd prime p is a sum of two squares if and only if p ≡ 1 (mod 4) (the existence half uses the Gaussian integers of Mathlib).
* `euclid_73`, `sq_73`, `wilson_13`: the worked examples.
* `cube_formula`: (a + b w)³ when w² = −c, and `last_step_2`, `last_step_26`: the integer solutions of b(3a² − 2b²) = 1 and b(3a² − 26b²) = 1.
* `missed_solution`: 207² + 26 = 35³ and 1² + 26 = 3³; `no_norm_three_26`: a² + 26b² ≠ 3.
* `hilbert_numbers`: 9, 21, 49 do not factor inside the numbers 1, 5, 9, 13, …, while 21·21 = 9·49.
* `p2_squared`: 2 is an integer combination of the generators of the square of the ideal (2, 1 + √−5); `p3_product`.
* `residues_11`, `split_3_7`: x² + 5 modulo 3, 7 and 11.
* `pell_powers`, `product_formula_12`, `descent_mod_3`.
* `class_number_formula`: 1.4048 < 2π·2/(2√20) < 1.4051, the value of L(1, χ) that belongs to h = 2.

Pure mathematics, so there is no experimental axiom. **Not proved here:** unique factorization in ℤ[√−2] (so the full solution of x² + 2 = y³ is
proved in the article and only its last step here), unique factorization into ideals, the finiteness of the class number, the class number formula,
Dirichlet's unit theorem and the class numbers of the table.
-/

namespace WikiPhysics.AlgebraicNumberTheoryBasics

theorem squares_mod_four : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide

theorem two_squares_iff (p : ℕ) (hp : p.Prime) (h2 : p % 2 = 1) : (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1 := by
  constructor
  · rintro ⟨a, b, h⟩
    by_contra h1
    have h3 : p % 4 = 3 := by omega
    have h4 : ((a : ZMod 4)) ^ 2 + ((b : ZMod 4)) ^ 2 = 3 := by
      have e : ((a ^ 2 + b ^ 2 : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
        rw [h, ZMod.natCast_eq_natCast_iff']
        omega
      push_cast at e
      exact e
    exact squares_mod_four _ _ h4
  · intro h1
    haveI := Fact.mk hp
    exact Nat.Prime.sq_add_sq (by omega)

theorem wilson_13 : (Nat.factorial 6) % 13 = 5 ∧ (5 ^ 2 + 1) % 13 = 0 := by decide

/-- the two divisions of the Euclidean algorithm for 73 and 27 + i -/
theorem euclid_73 : (73 : ℂ) - 3 * (27 + Complex.I) = -8 - 3 * Complex.I ∧
    (27 + Complex.I) = (-3 + Complex.I) * (-8 - 3 * Complex.I) := by
  have h := Complex.I_sq
  constructor
  · ring
  · linear_combination (3 : ℂ) * h

theorem sq_73 : (27 : ℤ) ^ 2 + 1 = 10 * 73 ∧ (8 : ℤ) ^ 2 + 3 ^ 2 = 73 ∧ (408 : ℤ) ^ 2 + 913 ^ 2 = 1000033 := by norm_num

theorem cube_formula {R : Type*} [CommRing R] (a b c w : R) (h : w ^ 2 = -c) :
    (a + b * w) ^ 3 = (a ^ 3 - 3 * c * a * b ^ 2) + (3 * a ^ 2 * b - c * b ^ 3) * w := by
  linear_combination (3 * a * b ^ 2 + b ^ 3 * w) * h

theorem last_step_2 (a b : ℤ) (h : b * (3 * a ^ 2 - 2 * b ^ 2) = 1) : b = 1 ∧ (a = 1 ∨ a = -1) := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with hb | hb
  · subst hb
    refine ⟨rfl, ?_⟩
    have h1 : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left; linarith
    · right; linarith
  · subst hb
    exfalso
    have : 3 * a ^ 2 = 1 := by linarith
    omega

theorem last_step_26 (a b : ℤ) (h : b * (3 * a ^ 2 - 26 * b ^ 2) = 1) : b = 1 ∧ (a = 3 ∨ a = -3) := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with hb | hb
  · subst hb
    refine ⟨rfl, ?_⟩
    have h1 : (a - 3) * (a + 3) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left; linarith
    · right; linarith
  · subst hb
    exfalso
    have : 3 * a ^ 2 = 25 := by linarith
    omega

theorem missed_solution : (5 : ℤ) ^ 2 + 2 = 3 ^ 3 ∧ (207 : ℤ) ^ 2 + 26 = 35 ^ 3 ∧ (1 : ℤ) ^ 2 + 26 = 3 ^ 3 := by norm_num

theorem no_norm_three_26 (a b : ℤ) : a ^ 2 + 26 * b ^ 2 ≠ 3 := by
  intro h
  have hb : b = 0 := by
    by_contra hb
    have h1 : 0 < b ^ 2 := by positivity
    have h2 := sq_nonneg a
    omega
  subst hb
  have h1 : a < 2 := by nlinarith
  have h2 : -2 < a := by nlinarith
  interval_cases a <;> norm_num at h

theorem hilbert_numbers : (21 : ℕ) * 21 = 9 * 49 ∧
    (∀ a ∈ Finset.range 50, ∀ b ∈ Finset.range 50, a % 4 = 1 → b % 4 = 1 → (a * b = 9 ∨ a * b = 21 ∨ a * b = 49) → a = 1 ∨ b = 1) := by
  constructor
  · norm_num
  · decide +kernel

theorem p2_squared {R : Type*} [CommRing R] (w : R) (h : w ^ 2 = -5) :
    (1 + w) ^ 2 = -4 + 2 * w ∧ 2 * (1 + w) - (1 + w) ^ 2 - 4 = 2 := by
  constructor
  · linear_combination h
  · linear_combination -h

theorem p3_product {R : Type*} [CommRing R] (w : R) (h : w ^ 2 = -5) : 3 * 3 - (1 + w) * (1 - w) = 3 := by
  linear_combination h

theorem residues_11 : ∀ x : ZMod 11, x ^ 2 + 5 ≠ 0 := by decide

theorem split_3_7 : (∀ x : ZMod 3, x ^ 2 + 5 = (x - 1) * (x + 1)) ∧ (∀ x : ZMod 7, x ^ 2 + 5 = (x - 3) * (x + 3)) := by decide

theorem forms : (3 : ℤ) ^ 2 + 5 * 2 ^ 2 = 29 ∧ (6 : ℤ) ^ 2 + 5 * 1 ^ 2 = 41 ∧ (2 : ℤ) * 1 ^ 2 + 2 * 1 * 1 + 3 * 1 ^ 2 = 7 ∧
    (2 : ℤ) * (-1) ^ 2 + 2 * (-1) * 3 + 3 * 3 ^ 2 = 23 := by norm_num

theorem pell_powers (s : ℝ) (h : s ^ 2 = 3) : (2 + s) ^ 2 = 7 + 4 * s ∧ (2 + s) ^ 3 = 26 + 15 * s ∧ (26 : ℝ) ^ 2 - 3 * 15 ^ 2 = 1 := by
  refine ⟨?_, ?_, by norm_num⟩
  · linear_combination h
  · linear_combination (6 + s) * h

theorem product_formula_12 : (12 : ℚ) * (1 / 4) * (1 / 3) = 1 := by norm_num

theorem descent_mod_3 : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide

theorem class_number_formula : (1.4048 : ℝ) < 2 * Real.pi * 2 / (2 * Real.sqrt 20) ∧ 2 * Real.pi * 2 / (2 * Real.sqrt 20) < (1.4051 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have s1 : (4.4721 : ℝ) < Real.sqrt 20 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 20 < (4.4722 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s0 : 0 < 2 * Real.sqrt 20 := by positivity
  constructor
  · rw [lt_div_iff₀ s0]; linarith
  · rw [div_lt_iff₀ s0]; linarith

theorem minkowski_bound : 2 / Real.pi * Real.sqrt 20 < 3 := by
  have p1 := Real.pi_gt_d4
  have s2 : Real.sqrt 20 < (4.4722 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
  linarith

end WikiPhysics.AlgebraicNumberTheoryBasics
