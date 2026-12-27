import Mathlib

/-!
# P vs NP course, unit 40: checks of the worked examples

Pure mathematics, no axioms added. The file checks the small computations of unit 40 only: the
three XOR equations whose sum is `0 = 1`, the count of 3-literal clauses used to show that P = NP
would refute the exponential time hypothesis, and the size of the factors `(log n)^c` for `c = 1/88`.
None of the 2026 theorems discussed in the unit is proved here, and nothing here bears on whether
P = NP, which is open.
-/

namespace PvsNPStatus

/-- the three equations x+y = 1, y+z = 1, x+z = 1 over bits have no solution -/
theorem xor_system_unsat : ∀ x y z : Bool,
    ¬ (xor x y = true ∧ xor y z = true ∧ xor x z = true) := by decide

/-- the reason: every variable occurs twice, so the left sides add up to 0 -/
theorem xor_system_sum : ∀ x y z : Bool, xor (xor x y) (xor (xor y z) (xor x z)) = false := by
  decide

/-- three choices among the 2n literals: 8 n^3 clauses, and at most n^4 of them once n is 8 or more -/
theorem clause_count (n : ℕ) (h : 8 ≤ n) : (2 * n) ^ 3 = 8 * n ^ 3 ∧ (2 * n) ^ 3 ≤ n ^ 4 := by
  constructor
  · ring
  · calc (2 * n) ^ 3 = 8 * n ^ 3 := by ring
      _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ h
      _ = n ^ 4 := by ring

/-- `1000^(1/88)` lies between 1.08 and 1.09 -/
theorem factor_at_two_pow_thousand :
    ((108 : ℚ) / 100) ^ 88 < 1000 ∧ (1000 : ℚ) < (109 / 100) ^ 88 := by norm_num

/-- a factor of 1.1 needs `log n` near 4391 -/
theorem ten_percent : (4390 : ℚ) < (11 / 10) ^ 88 ∧ ((11 : ℚ) / 10) ^ 88 < 4392 := by norm_num

/-- a circuit in which every one of n inputs feeds a gate with two inputs has more than n/3 gates -/
theorem gates_from_inputs (n s : ℕ) (hn : 0 < n) (h : n ≤ 2 * s) : n < 3 * s := by omega

end PvsNPStatus
