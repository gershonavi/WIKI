import Mathlib

/-!
# Binomial coefficient — מקדם בינומי

* `pascal`, `symmetry`, `row_sum`, `binomial_theorem`, `factorial_formula`: the identities (Mathlib, restated); `hockey_stick` by induction.
* `prime_row`: p divides C(p, k) for 0 < k < p. `freshman`: (a + b)^p = a^p + b^p modulo p.
* `ratio`: C(n,k+1)(k+1) = C(n,k)(n−k), the step behind the bell curve.
* `stars_and_bars`: 20 ways to put 3 quanta in 4 atoms, by direct count. `lattice_paths`: 10 paths by direct count.
* `lucas_example`, `kummer_example`, `lotto`, `sqrt_series`: the numerical examples.

Pure mathematics, so no experimental axiom. **Not proved here:** Stirling's formula, the normal limit, Lucas's and Kummer's theorems in general.
-/

namespace WikiPhysics.BinomialCoefficientMain

theorem factorial_formula (n k : ℕ) (h : k ≤ n) : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
  Nat.choose_mul_factorial_mul_factorial h

theorem pascal (n k : ℕ) : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k

theorem symmetry (n k : ℕ) (h : k ≤ n) : n.choose (n - k) = n.choose k := Nat.choose_symm h

theorem row_sum (n : ℕ) : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n

theorem binomial_theorem (a b : ℚ) (n : ℕ) : (a + b) ^ n = ∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k) * n.choose k := add_pow a b n

theorem hockey_stick (k n : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero =>
    rcases k with _ | k
    · simp
    · simp only [zero_add, Finset.sum_range_one]
      rw [Nat.choose_eq_zero_of_lt (show 0 < k + 1 by omega), Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega)]
  | succ n ih => rw [Finset.sum_range_succ, ih, pascal (n + 1) k]; omega

theorem ratio (n k : ℕ) : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k

theorem prime_row (p k : ℕ) (hp : p.Prime) (h0 : k ≠ 0) (h1 : k < p) : p ∣ p.choose k := hp.dvd_choose_self h0 h1

theorem freshman (p : ℕ) [Fact p.Prime] (a b : ZMod p) : (a + b) ^ p = a ^ p + b ^ p := by
  rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card]

theorem lotto : Nat.choose 49 6 = 13983816 := by norm_num [Nat.choose]

theorem square_sum : ∑ j ∈ Finset.range 5, (Nat.choose 4 j) ^ 2 = 70 ∧ Nat.choose 8 4 = 70 := by decide

theorem vandermonde_example : ∑ j ∈ Finset.range 6, Nat.choose 6 j * Nat.choose 4 (5 - j) = Nat.choose 10 5 := by decide

/-- 3 quanta among 4 atoms, counted directly -/
theorem stars_and_bars : ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)).filter
    (fun p => p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val = 3)).card = 20 ∧ Nat.choose 6 3 = 20 := by
  constructor
  · decide +kernel
  · decide

/-- five steps, two of them north -/
theorem lattice_paths : ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2)).filter
    (fun p => p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.1.val + p.2.2.2.2.val = 2)).card = 10 ∧ Nat.choose 5 2 = 10 := by
  constructor
  · decide +kernel
  · decide

theorem lucas_example : 2 * 7 ^ 3 + 6 * 7 ^ 2 + 2 * 7 + 6 = 1000 ∧ 0 * 7 ^ 3 + 6 * 7 ^ 2 + 0 * 7 + 6 = 300 ∧
    Nat.choose 2 0 * Nat.choose 6 6 * Nat.choose 2 0 * Nat.choose 6 6 = 1 := by decide

theorem kummer_example : Nat.choose 10 4 = 210 ∧ 210 % 2 = 0 ∧ 210 % 4 ≠ 0 := by decide

theorem row_seven : (List.range 8).map (Nat.choose 7) = [1, 7, 21, 35, 35, 21, 7, 1] := by decide

theorem sqrt_series : (1 + 1 / 2 * (1 / 10) - 1 / 8 * (1 / 10) ^ 2 + 1 / 16 * (1 / 10) ^ 3 : ℚ) = 1.0488125 ∧
    (1.0488 : ℚ) ^ 2 < 1.1 ∧ (1.1 : ℚ) < 1.04881 ^ 2 := by norm_num

theorem half_coefficients : (1 / 2 : ℚ) * (1 / 2 - 1) / 2 = -1 / 8 ∧ (1 / 2 : ℚ) * (1 / 2 - 1) * (1 / 2 - 2) / 6 = 1 / 16 := by norm_num

end WikiPhysics.BinomialCoefficientMain
