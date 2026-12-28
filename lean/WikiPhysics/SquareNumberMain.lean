import Mathlib

/-!
# Square number — מספר ריבועי

* `odd_sum`, `consecutive_difference`, `two_triangular`, `sum_of_squares`, `sum_of_cubes`: the sums, for every n.
* `odd_is_difference`, `four_k_is_difference`, `two_mod_four_not_difference`: which numbers are differences of two squares.
* `last_digit`, `mod_eight`: the residue filters; `filter_counts`: 12, 16 and 21 residues modulo 64, 63 and 65.
* `sqrt_irrational`: if m is not a square then √m is irrational (Mathlib), and `not_square_between`.
* `prime_two_squares`, `four_squares`: Fermat's and Lagrange's theorems (Mathlib); `brahmagupta`.
* `pythagorean`, `pell_step`, `newton_2025`, `cannonball`, and the other numbers of the article.
* `hundred_doors`: among 1, …, 36 exactly the squares have an odd number of divisors (checked by computation; the article gives the proof).

Pure mathematics, so no experimental axiom. **Not proved here:** that 24 is the only solution of the cannonball problem, that four squares are
never in arithmetic progression.
-/

namespace WikiPhysics.SquareNumberMain

theorem consecutive_difference (n : ℤ) : (n + 1) ^ 2 - n ^ 2 = 2 * n + 1 := by ring

theorem odd_sum (n : ℕ) : ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem two_triangular (n : ℚ) : n * (n - 1) / 2 + n * (n + 1) / 2 = n ^ 2 := by ring

theorem odd_is_difference (k : ℤ) : 2 * k + 1 = (k + 1) ^ 2 - k ^ 2 := by ring

theorem four_k_is_difference (k : ℤ) : 4 * k = (k + 1) ^ 2 - (k - 1) ^ 2 := by ring

theorem square_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; rw [hk, show (k + k) ^ 2 = 4 * k ^ 2 by ring]; omega
  · right; rw [hk, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega

theorem two_mod_four_not_difference (n a b : ℤ) (hn : n % 4 = 2) : a ^ 2 - b ^ 2 ≠ n := by
  intro h
  rcases square_mod_four a with h1 | h1 <;> rcases square_mod_four b with h2 | h2 <;> omega

theorem three_mod_four_not_sum (n a b : ℤ) (hn : n % 4 = 3) : a ^ 2 + b ^ 2 ≠ n := by
  intro h
  rcases square_mod_four a with h1 | h1 <;> rcases square_mod_four b with h2 | h2 <;> omega

theorem last_digit : ∀ x : ZMod 10, x ^ 2 ∈ ({0, 1, 4, 5, 6, 9} : Finset (ZMod 10)) := by decide

theorem mod_eight : ∀ x : ZMod 8, x.val % 2 = 1 → x ^ 2 = 1 := by decide

theorem filter_counts :
    ((List.range 64).map (fun x => x * x % 64)).dedup.length = 12 ∧
    ((List.range 63).map (fun x => x * x % 63)).dedup.length = 16 ∧
    ((List.range 65).map (fun x => x * x % 65)).dedup.length = 21 := by decide +kernel

theorem filter_share : (12 / 64 * (16 / 63) * (21 / 65) : ℚ) < 16 / 1000 := by norm_num

theorem hundred_doors : ∀ n ∈ Finset.Icc 1 36,
    ((Finset.Icc 1 n).filter (fun d => n % d = 0)).card % 2 = 1 ↔ n ∈ ({1, 4, 9, 16, 25, 36} : Finset ℕ) := by decide +kernel

theorem not_square_between (n m : ℕ) (h1 : n ^ 2 < m) (h2 : m < (n + 1) ^ 2) : ¬ ∃ k, k ^ 2 = m := by
  rintro ⟨k, rfl⟩
  have a : n < k := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le k) h1
  have b : k < n + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  omega

theorem sqrt_irrational (m : ℕ) (h : ¬ IsSquare m) : Irrational (Real.sqrt m) := by
  rw [irrational_sqrt_natCast_iff]; exact h

theorem fermat_factoring : 100 ^ 2 - 9991 = 3 ^ 2 ∧ 9991 = 97 * 103 ∧ 47 * 53 = 50 ^ 2 - 3 ^ 2 := by norm_num

theorem ending_in_five (a : ℕ) : (10 * a + 5) ^ 2 = 100 * (a * (a + 1)) + 25 := by ring

theorem near_fifty (m : ℤ) : (50 + m) ^ 2 = 100 * (25 + m) + m ^ 2 := by ring

theorem newton_2025 : ((50 : ℚ) + 2025 / 50) / 2 = 45.25 ∧ 45 ^ 2 = 2025 := by norm_num

theorem sum_of_squares (n : ℕ) : 6 * ∑ k ∈ Finset.range (n + 1), k ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

theorem sum_of_cubes (n : ℕ) : 4 * ∑ k ∈ Finset.range (n + 1), k ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

theorem cannonball : 24 * 25 * 49 / 6 = 70 ^ 2 := by norm_num

theorem brahmagupta (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by ring

theorem sixty_five : 65 = 4 ^ 2 + 7 ^ 2 ∧ 65 = 1 ^ 2 + 8 ^ 2 := by norm_num

theorem prime_two_squares (p : ℕ) [Fact p.Prime] (h : p % 4 ≠ 3) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := Nat.Prime.sq_add_sq h

theorem four_squares (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := Nat.sum_four_squares n

theorem pythagorean (u v : ℤ) : (2 * u * v) ^ 2 + (u ^ 2 - v ^ 2) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by ring

theorem pell_step (x y : ℤ) (h : x ^ 2 - 2 * y ^ 2 = 1) : (3 * x + 4 * y) ^ 2 - 2 * (2 * x + 3 * y) ^ 2 = 1 := by
  linear_combination h

theorem square_triangular : 8 * 9 / 2 = 6 ^ 2 ∧ 49 * 50 / 2 = 35 ^ 2 := by norm_num

end WikiPhysics.SquareNumberMain
