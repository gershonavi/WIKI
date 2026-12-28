import Mathlib

/-!
# Class field theory — תורת שדות המחלקה

* `sqrt_five`: for an odd prime p, 5 is a square mod p iff p is a square mod 5 (quadratic reciprocity from Mathlib).
* `seven_eleven`, `seven_five`: the numerical examples of (p*/q) = (q/p).
* `cubic_seven_roots`, `cubic_seven_no_root`: x³ + x² − 2x − 1 (the cubic subfield of ℚ(ζ₇)).
* `norm_form`, `trivial_class_mod_six`: α = 1 + 6(a + bω) has norm x² + 27y², and conversely x + 3y√−3 ≡ x + 3y (mod 6).
* `two_is_cube`, `two_not_cube`: the cubic character of 2 for the primes of the article.
* `gauss_mod_three`: if p = a² + b² and 3 ∤ p then 3 ∣ ab iff p ≡ 1 (mod 3).
* `fourteen`: the example with ℚ(√−14); `gaussian_square`: (1 + i)² = 2i as a pair identity.
* `discriminants`.

Pure mathematics, so there is no experimental axiom. **Not proved here:** Artin reciprocity, the existence theorem, Kronecker–Weber,
the density arguments and the general product formula.
-/

namespace WikiPhysics.ClassFieldTheoryBasics

theorem sqrt_five (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : IsSquare ((5 : ℕ) : ZMod p) ↔ IsSquare (p : ZMod 5) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp).symm

theorem squares_mod_five : ∀ x : ZMod 5, x ≠ 0 → (IsSquare x ↔ x = 1 ∨ x = 4) := by decide

theorem seven_eleven : (2 : ZMod 7) ^ 2 = 11 ∧ (2 : ZMod 11) ^ 2 = -7 := by decide

theorem seven_five : (∀ x : ZMod 7, x ^ 2 ≠ 5) ∧ (∀ x : ZMod 5, x ^ 2 ≠ -7) := by decide

theorem cubic_seven_roots : (∃ x : ZMod 13, x ^ 3 + x ^ 2 - 2 * x - 1 = 0) ∧ (∃ x : ZMod 29, x ^ 3 + x ^ 2 - 2 * x - 1 = 0) := by decide

theorem cubic_seven_no_root : (∀ x : ZMod 2, x ^ 3 + x ^ 2 - 2 * x - 1 ≠ 0) ∧ (∀ x : ZMod 3, x ^ 3 + x ^ 2 - 2 * x - 1 ≠ 0) ∧
    (∀ x : ZMod 5, x ^ 3 + x ^ 2 - 2 * x - 1 ≠ 0) ∧ (∀ x : ZMod 11, x ^ 3 + x ^ 2 - 2 * x - 1 ≠ 0) := by decide

/-- the norm of u + vω is u² − uv + v² -/
theorem norm_form (a b : ℤ) : (1 + 6 * a) ^ 2 - (1 + 6 * a) * (6 * b) + (6 * b) ^ 2 = (1 + 6 * a - 3 * b) ^ 2 + 27 * b ^ 2 := by ring

/-- x + 3y√−3 = (x + 3y) + 6y ω -/
theorem trivial_class_mod_six (x y : ℤ) : (x + 3 * y) ^ 2 - (x + 3 * y) * (6 * y) + (6 * y) ^ 2 = x ^ 2 + 27 * y ^ 2 := by ring

theorem unit_mod_six (n : ZMod 6) (h : IsUnit n) : n = 1 ∨ n = -1 := by
  revert h; revert n; decide

theorem two_is_cube : (4 : ℤ) ^ 3 = 2 + 31 * 2 ∧ (20 : ℤ) ^ 3 = 2 + 43 * 186 := by norm_num

theorem forms_27 : (31 : ℤ) = 2 ^ 2 + 27 * 1 ^ 2 ∧ (43 : ℤ) = 4 ^ 2 + 27 * 1 ^ 2 ∧ (109 : ℤ) = 1 ^ 2 + 27 * 2 ^ 2 ∧
    (127 : ℤ) = 10 ^ 2 + 27 * 1 ^ 2 ∧ (157 : ℤ) = 7 ^ 2 + 27 * 2 ^ 2 := by norm_num

theorem two_not_cube : (∀ x : ZMod 7, x ^ 3 ≠ 2) ∧ (∀ x : ZMod 13, x ^ 3 ≠ 2) ∧ (∀ x : ZMod 19, x ^ 3 ≠ 2) := by decide

theorem gauss_mod_three : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 ≠ 0 → (a * b = 0 ↔ a ^ 2 + b ^ 2 = 1) := by decide

theorem fourteen : (23 : ℤ) = 3 ^ 2 + 14 * 1 ^ 2 ∧ ((3 : ℤ) ^ 2 + 1) ^ 2 = 8 + 23 * 4 ∧ (5 : ℤ) ^ 2 = -14 + 13 * 3 := by norm_num

theorem thirteen_not (x y : ℤ) : x ^ 2 + 14 * y ^ 2 ≠ 13 := by
  intro h
  have hy : y ^ 2 < 1 := by nlinarith [sq_nonneg x]
  have hy0 : y = 0 := by
    have : y ^ 2 = 0 := le_antisymm (by omega) (sq_nonneg y)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  subst hy0
  have h1 : x ≤ 3 := by nlinarith
  have h2 : -3 ≤ x := by nlinarith
  interval_cases x <;> omega

/-- real and imaginary part of (1 + i)² -/
theorem gaussian_square : (1 : ℤ) * 1 - 1 * 1 = 0 ∧ (1 : ℤ) * 1 + 1 * 1 = 2 := by norm_num

theorem class_numbers : (8 : ℕ) / 4 = 2 ∧ (3 * 6 : ℕ) / 6 = 3 := by norm_num

/-- discriminant of x³ + b x² + c x + d is b²c² − 4c³ − 4b³d − 27d² + 18bcd -/
theorem discriminants : (1 : ℤ) ^ 2 * (-2) ^ 2 - 4 * (-2) ^ 3 - 4 * 1 ^ 3 * (-1) - 27 * (-1) ^ 2 + 18 * 1 * (-2) * (-1) = 7 * 7 ∧
    (-27 : ℤ) * (-2) ^ 2 = -3 * 36 := by norm_num

end WikiPhysics.ClassFieldTheoryBasics
