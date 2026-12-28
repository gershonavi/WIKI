import Mathlib

/-!
# Arithmetic progression — סדרה חשבונית

* `sum_formula`: 2 Σ_{k<n} (a + k d) = n (2a + (n − 1) d); `sum_squares`: 6 Σ k² ; `variance_identity`.
* `middle_term`: a term is the mean of its neighbours iff the differences agree.
* `rhind_40`, `hundred`, `odd_product`, `odd_sum`.
* `common_terms`: x ≡ 3 (mod 7) and x ≡ 2 (mod 5) iff x ≡ 17 (mod 35); `covering`: five progressions cover ℤ.
* `right_triangle`, `three_squares`, `squares_from_triple`.
* `van_der_waerden_nine`: every 2-colouring of nine numbers has a monochromatic 3-term progression; `eight_is_not_enough`.
* `ten_primes`: 199 + 210 k is prime for k < 10.

Pure mathematics, so there is no experimental axiom. **Not proved here:** the theorems of Dirichlet, van der Waerden (general case),
Szemerédi and Green–Tao, and the absence of four squares in arithmetic progression.
-/

namespace WikiPhysics.ArithmeticProgressionBasics

open Finset

theorem sum_formula (a d : ℤ) (n : ℕ) : 2 * ∑ k ∈ range n, (a + k * d) = n * (2 * a + (n - 1) * d) := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_squares (n : ℕ) : 6 * ∑ k ∈ range (n + 1), (k : ℤ) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem variance_identity (n : ℚ) : (n + 1) * (2 * n + 1) / 6 - ((n + 1) / 2) ^ 2 = (n ^ 2 - 1) / 12 := by ring

theorem middle_term (x y z : ℝ) : y = (x + z) / 2 ↔ z - y = y - x := by
  constructor <;> intro h <;> linarith

theorem rhind_40 (m d : ℚ) (h1 : (m - 2 * d) + (m - d) + m + (m + d) + (m + 2 * d) = 100)
    (h2 : (m + (m + d) + (m + 2 * d)) = 7 * ((m - 2 * d) + (m - d))) : m = 20 ∧ d = 55 / 6 := by
  constructor <;> linarith

theorem rhind_shares : (20 : ℚ) - 2 * (55 / 6) = 5 / 3 ∧ (20 : ℚ) - 55 / 6 = 65 / 6 ∧ (20 : ℚ) + 55 / 6 = 175 / 6 ∧ (20 : ℚ) + 2 * (55 / 6) = 115 / 3 := by
  norm_num

theorem hundred : (18 + 19 + 20 + 21 + 22 : ℕ) = 100 ∧ (9 + 10 + 11 + 12 + 13 + 14 + 15 + 16 : ℕ) = 100 := by norm_num

theorem odd_sum (n : ℕ) : ∑ k ∈ range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

theorem odd_product : (1 * 3 * 5 * 7 * 9 * 11 * 13 * 15 * 17 * 19 : ℕ) = 654729075 := by norm_num

theorem common_terms (x : ℤ) : x % 7 = 3 ∧ x % 5 = 2 ↔ x % 35 = 17 := by omega

theorem covering (x : ℤ) : x % 2 = 0 ∨ x % 3 = 0 ∨ x % 4 = 1 ∨ x % 6 = 5 ∨ x % 12 = 7 := by omega

theorem right_triangle (b d : ℝ) (hb : b ≠ 0) (h : (b - d) ^ 2 + b ^ 2 = (b + d) ^ 2) : b = 4 * d := by
  have h1 : b * (b - 4 * d) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hb
  · linarith

theorem three_squares : (5 : ℤ) ^ 2 - 1 ^ 2 = 24 ∧ (7 : ℤ) ^ 2 - 5 ^ 2 = 24 := by norm_num

theorem squares_from_triple (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : c ^ 2 - (a - b) ^ 2 = 2 * a * b ∧ (a + b) ^ 2 - c ^ 2 = 2 * a * b := by
  constructor <;> rw [← h] <;> ring

theorem van_der_waerden_nine : ∀ a b c d e f g h i : Bool,
    (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (c = d ∧ d = e) ∨ (d = e ∧ e = f) ∨ (e = f ∧ f = g) ∨ (f = g ∧ g = h) ∨ (g = h ∧ h = i) ∨
    (a = c ∧ c = e) ∨ (b = d ∧ d = f) ∨ (c = e ∧ e = g) ∨ (d = f ∧ f = h) ∨ (e = g ∧ g = i) ∨
    (a = d ∧ d = g) ∨ (b = e ∧ e = h) ∨ (c = f ∧ f = i) ∨ (a = e ∧ e = i) := by decide

/-- the colouring R R B B R R B B of 1, …, 8 -/
def colour (n : ℕ) : Bool := n % 4 = 1 ∨ n % 4 = 2

theorem eight_is_not_enough : ∀ a ∈ Icc 1 8, ∀ d ∈ Icc 1 4, a + 2 * d ≤ 8 → ¬ (colour a = colour (a + d) ∧ colour (a + d) = colour (a + 2 * d)) := by decide

theorem ten_primes : Nat.Prime 199 ∧ Nat.Prime 409 ∧ Nat.Prime 619 ∧ Nat.Prime 829 ∧ Nat.Prime 1039 ∧ Nat.Prime 1249 ∧ Nat.Prime 1459 ∧
    Nat.Prime 1669 ∧ Nat.Prime 1879 ∧ Nat.Prime 2089 := by norm_num

theorem primorial_23 : (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 : ℕ) = 223092870 := by norm_num

theorem compound_interest : (2653 : ℝ) < 1000 * 1.05 ^ 20 ∧ (1000 : ℝ) * 1.05 ^ 20 < 2654 := by constructor <;> norm_num

end WikiPhysics.ArithmeticProgressionBasics
