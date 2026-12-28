import Mathlib

/-!
# Euler's totient function — פונקציית אוילר

General theorems (from Mathlib): `multiplicative`, `prime_power`, `divisor_sum`, `euler_theorem`. Worked numbers: `values`, `example_360`, `last_digits`,
`rsa_key`, `rsa_round_trip`, `factors_from_phi`, `sum_to_100`, `solutions_of_8`, `no_14`.

Pure mathematics; no experimental axiom. **Not checked:** the average order 3N²/π², the lower bound with log log n, the theorems of Ford, Cohen–Hagis and Gauss–Wantzel.
-/

namespace WikiPhysics.EulerTotientBasics

open Nat

theorem multiplicative (m n : ℕ) (h : m.Coprime n) : φ (m * n) = φ m * φ n := Nat.totient_mul h

theorem prime_power (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : φ (p ^ k) = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk

theorem divisor_sum (n : ℕ) : ∑ d ∈ n.divisors, φ d = n := Nat.sum_totient n

theorem euler_theorem (a n : ℕ) (h : a.Coprime n) : a ^ φ n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h

theorem values : φ 9 = 6 ∧ φ 12 = 4 ∧ φ 15 = 8 ∧ φ 20 = 8 ∧ φ 30 = 8 ∧ φ 100 = 40 := by decide +kernel

theorem example_360 : φ 360 = 96 := by decide +kernel

theorem needs_coprime : φ 4 ≠ φ 2 * φ 2 := by decide +kernel

theorem last_digits : 7 ^ 222 % 100 = 49 ∧ 3 ^ 8 % 20 = 1 ∧ 3 ^ 4 % 20 = 1 := by norm_num

theorem rsa_key : 61 * 53 = 3233 ∧ 60 * 52 = 3120 ∧ 17 * 2753 = 15 * 3120 + 1 := by norm_num

theorem rsa_round_trip : 65 ^ 17 % 3233 = 2790 ∧ 2790 ^ 2753 % 3233 = 65 := by
  constructor
  · norm_num
  · decide +kernel

theorem factors_from_phi (x : ℤ) : x ^ 2 - 114 * x + 3233 = (x - 61) * (x - 53) ∧ (3233 - 3120 + 1 : ℤ) = 114 := by
  constructor
  · ring
  · norm_num

theorem sum_to_100 : ∑ n ∈ Finset.Icc 1 100, φ n = 3044 := by decide +kernel

theorem solutions_of_8 : (Finset.range 61).filter (fun n => φ n = 8) = {15, 16, 20, 24, 30} := by decide +kernel

theorem no_14 : (Finset.range 100).filter (fun n => φ n = 14) = ∅ := by decide +kernel

end WikiPhysics.EulerTotientBasics
