import Mathlib

/-!
# Quantum Fourier transform — התמרת פורייה קוונטית

* `geometric_zero`: for q ≠ 1 with q^N = 1 the sum 1 + q + … + q^(N−1) vanishes (the reason the transform is unitary).
* `row_products`: representative products of the rows (1,1,1,1), (1,i,−1,−i), (1,−1,1,−1), (1,−i,−1,i) with conjugates: 4 or 0.
* `period_two`, `period_two_shifted`: its action on (1,0,1,0) and (0,1,0,1).
* `sixteen_peak`, `sixteen_other`: with i⁴ = 1 the four arrows line up for y = 4 and cancel for y = 1.
* `gate_count`: 1 + 2 + … + n = n(n+1)/2; `gates_50`, `gates_2048`.
* `dropped_angles`: 2048·2π/2¹⁶ < 0.197 bounds the sum of the omitted rotations for n = 2048, m = 16.
* `order_of_seven`, `factors_of_15`; `nearest_bound`: 4/π² > 0.4.

No experimental axiom: this is mathematics.
-/

namespace WikiPhysics.QuantumFourierBasics

theorem geometric_zero (q : ℂ) (N : ℕ) (hq : q ≠ 1) (h : q ^ N = 1) : ∑ k ∈ Finset.range N, q ^ k = 0 := by
  rw [geom_sum_eq hq, h, sub_self, zero_div]

theorem row_products :
    (1 : ℂ) * 1 + Complex.I * (-Complex.I) + (-1) * (-1) + (-Complex.I) * Complex.I = 4 ∧
    (1 : ℂ) * 1 + 1 * (-Complex.I) + 1 * (-1) + 1 * Complex.I = 0 ∧
    (1 : ℂ) * 1 + Complex.I * (-1) + (-1) * 1 + (-Complex.I) * (-1) = 0 ∧
    (1 : ℂ) * 1 + Complex.I * Complex.I + (-1) * (-1) + (-Complex.I) * (-Complex.I) = 0 := by
  have h := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-2) * h
  · ring
  · ring
  · linear_combination 2 * h

theorem period_two : (1 : ℂ) + 1 = 2 ∧ (1 : ℂ) + (-1) = 0 ∧ (1 : ℂ) + 1 = 2 ∧ (1 : ℂ) + (-1) = 0 := by norm_num

theorem period_two_shifted : (1 : ℂ) + 1 = 2 ∧ Complex.I + -Complex.I = 0 ∧ (-1 : ℂ) + (-1) = -2 ∧ -Complex.I + Complex.I = 0 := by
  refine ⟨by norm_num, by ring, by norm_num, by ring⟩

/-- adding 2 in the Fourier basis: multiply entry y of (1, i, −1, −i) by (−1)^y to get (1, −i, −1, i) -/
theorem fourier_adder : (1 : ℂ) * 1 = 1 ∧ Complex.I * (-1) = -Complex.I ∧ (-1 : ℂ) * 1 = -1 ∧ -Complex.I * (-1) = Complex.I := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- N = 16, r = 4: the phase per step is e^(2πi·4y/16) = i^y -/
theorem sixteen_peak : ∑ k ∈ Finset.range 4, (Complex.I ^ 4) ^ k = 4 := by
  have h : Complex.I ^ 4 = 1 := Complex.I_pow_four
  rw [h]; norm_num

theorem sixteen_other : ∑ k ∈ Finset.range 4, Complex.I ^ k = 0 := by
  apply geometric_zero Complex.I 4 _ Complex.I_pow_four
  intro h
  have := congrArg Complex.re h
  simp at this

theorem gate_count (n : ℕ) : (∑ k ∈ Finset.range (n + 1), k) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem gates_50 : 50 * 51 / 2 = 1275 ∧ 2048 * 2049 / 2 = 2098176 ∧ 3 * 4 / 2 = 6 := by norm_num

theorem dropped_angles : 2048 * (2 * Real.pi / 2 ^ 16) < 0.197 := by
  have p2 := Real.pi_lt_d4
  norm_num
  linarith

theorem order_of_seven : 7 ^ 1 % 15 = 7 ∧ 7 ^ 2 % 15 = 4 ∧ 7 ^ 3 % 15 = 13 ∧ 7 ^ 4 % 15 = 1 := by norm_num

theorem factors_of_15 : Nat.gcd (7 ^ 2 - 1) 15 = 3 ∧ Nat.gcd (7 ^ 2 + 1) 15 = 5 := by decide +kernel

theorem nearest_bound : (0.405 : ℝ) < 4 / Real.pi ^ 2 := by
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

end WikiPhysics.QuantumFourierBasics
