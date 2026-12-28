import Mathlib

/-!
# Parity (mathematics) — זוגיות

* `even_or_odd`, `sum_rules`, `product_rules`, `square_parity`, `consecutive_product`: the rules.
* `last_digit`, `base_seven`: how to read the parity in base 10 and in an odd base.
* `domino`: a domino covers one square of each colour; `mutilated_board`: the cut board has 30 and 32 squares of the two colours.
* `handshake`: a sum of numbers 2e has an even number of odd terms (stated for four regions: Königsberg's 5, 3, 3, 3).
* `sqrt_two`: the parity proof that a² = 2b² has no solution with b ≠ 0 (through Mathlib's irrationality of √2).
* `inversions`, `parity_bit`, `double_error`, `raid`: permutations and codes. `legs_not_both_odd`: Pythagorean triangles.
* `even_odd_decomposition`, `exp_decomposition`; `collatz_seven`.

Pure mathematics, so no experimental axiom. **Not proved here:** the general theorem on the sign of a permutation and the 15-puzzle.
-/

namespace WikiPhysics.ParityMain

theorem even_or_odd (n : ℤ) : Even n ∨ Odd n := Int.even_or_odd n

theorem zero_even : Even (0 : ℤ) := ⟨0, by norm_num⟩

theorem sum_rules (a b : ℤ) (ha : Odd a) (hb : Odd b) : Even (a + b) := ha.add_odd hb

theorem mixed_sum (a b : ℤ) (ha : Even a) (hb : Odd b) : Odd (a + b) := ha.add_odd hb

theorem product_rules (a b : ℤ) : Odd (a * b) ↔ Odd a ∧ Odd b := Int.odd_mul

theorem square_parity (n : ℤ) : Even (n ^ 2) ↔ Even n := by
  rw [Int.even_pow' (by norm_num)]

theorem consecutive_product (n : ℤ) : Even (n * (n + 1)) := Int.even_mul_succ_self n

theorem last_digit (a b : ℤ) : (10 * a + b) % 2 = b % 2 := by omega

/-- in base 7 the parity is that of the digit sum -/
theorem base_seven (a b d : ℤ) : (49 * a + 7 * b + d) % 2 = (a + b + d) % 2 := by omega

theorem base_seven_example : 1 * 49 + 2 * 7 + 4 = 67 ∧ 67 % 2 = 1 ∧ (1 + 2 + 4) % 2 = 1 := by norm_num

theorem domino (x y : ℤ) : (x + y) % 2 ≠ (x + 1 + y) % 2 ∧ (x + y) % 2 ≠ (x + (y + 1)) % 2 := by omega

/-- the board without the corners (0,0) and (7,7) -/
def board : Finset (Fin 8 × Fin 8) := Finset.univ.filter (fun p => p ≠ (0, 0) ∧ p ≠ (7, 7))

theorem mutilated_board : board.card = 62 ∧
    (board.filter (fun p => (p.1.val + p.2.val) % 2 = 0)).card = 30 ∧
    (board.filter (fun p => (p.1.val + p.2.val) % 2 = 1)).card = 32 := by decide +kernel

theorem handshake (a b d f e : ℤ) (h : a + b + d + f = 2 * e) : (a % 2 + b % 2 + d % 2 + f % 2) % 2 = 0 := by omega

theorem koenigsberg : 5 + 3 + 3 + 3 = 2 * 7 := by norm_num

theorem sqrt_two (a b : ℤ) (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  have hbq : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have h1 : ((a : ℝ) / b) ^ 2 = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hbq)]; exact_mod_cast h
  have h2 : Real.sqrt 2 = |(a : ℝ) / b| := by rw [← h1, Real.sqrt_sq_eq_abs]
  have h3 := irrational_sqrt_two
  rw [h2] at h3
  apply h3
  exact ⟨|(a : ℚ) / b|, by push_cast; rfl⟩

/-- number of inversions of a list of three -/
def inversions (a b d : ℕ) : ℕ := (if a > b then 1 else 0) + (if a > d then 1 else 0) + (if b > d then 1 else 0)

theorem inversion_examples : inversions 3 1 2 = 2 ∧ inversions 3 2 1 = 3 ∧ inversions 1 2 3 = 0 := by decide

theorem parity_bit : (1 + 0 + 1 + 1 + 0 + 0 + 1 + 0) % 2 = 0 := by norm_num

/-- one flipped bit changes the parity, two flipped bits do not -/
theorem double_error : ∀ s x y : ZMod 2, s + (x + 1) ≠ s + x ∧ s + (x + 1) + (y + 1) = s + x + y := by decide

theorem raid : 0b101 ^^^ 0b011 = 0b110 ∧ 0b101 ^^^ 0b110 = 0b011 := by decide

theorem legs_not_both_odd (a b k : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 1) : a ^ 2 + b ^ 2 ≠ k ^ 2 := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x, a = 2 * x + 1 := ⟨a / 2, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, b = 2 * y + 1 := ⟨b / 2, by omega⟩
  have h1 : k ^ 2 = 4 * (x ^ 2 + x + y ^ 2 + y) + 2 := by rw [← h, hx, hy]; ring
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have : (m + m) ^ 2 = 4 * m ^ 2 := by ring
    rw [hm, this] at h1; omega
  · have : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
    rw [hm, this] at h1; omega

theorem even_odd_decomposition (f : ℝ → ℝ) (x : ℝ) : f x = (f x + f (-x)) / 2 + (f x - f (-x)) / 2 := by ring

theorem exp_decomposition (x : ℝ) : Real.exp x = Real.cosh x + Real.sinh x := (Real.cosh_add_sinh x).symm

def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatz_seven : collatz^[16] 7 = 1 := by decide

end WikiPhysics.ParityMain
