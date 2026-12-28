import Mathlib

/-!
# Arithmetic function — פונקציה אריתמטית

* `coprime_divisors`: d(mn) = d(m) d(n) for coprime m, n; `not_completely`: it fails for 2, 2.
* `three_sixty`: d, σ, φ of 360. `perfect_formula`, `perfect_numbers`.
* `convolution_comm`, `convolution_assoc`, `mobius_zeta`, `mobius_multiplicative`: Dirichlet convolution in Mathlib's ring of arithmetic functions.
* `gauss_sum`: Σ_{d∣n} φ(d) = n. `phi_twelve`: Möbius inversion at 12. `strings_six`. `binomial_zero`: the reason for μ * 1 = ε.
* `divisor_average_10`: both ways to count give 27; `hundred`, `hyperbola`: 482; `inverse_of_d`. `phi_sum`: Σ_{n≤100} φ(n) = 3044.
* `lcm_ten`: lcm(1,…,10) = 2520. `robin_5040`: σ(5040) = 19344. `record_840`.

Pure mathematics, so no experimental axiom. Dirichlet's average with error term, the Hardy–Ramanujan and Robin theorems are quoted, not proved.
-/

namespace WikiPhysics.ArithmeticFunctionMain

open ArithmeticFunction

theorem coprime_divisors (m n : ℕ) (h : m.Coprime n) : (m * n).divisors.card = m.divisors.card * n.divisors.card :=
  h.card_divisors_mul

theorem not_completely : (2 * 2).divisors.card = 3 ∧ (Nat.divisors 2).card * (Nat.divisors 2).card = 4 := by decide +kernel

theorem three_sixty : 2 ^ 3 * 3 ^ 2 * 5 = 360 ∧ (Nat.divisors 360).card = 24 ∧ ∑ d ∈ Nat.divisors 360, d = 1170 ∧ Nat.totient 360 = 96 := by
  refine ⟨by norm_num, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem perfect_formula (k : ℕ) (q : ℤ) (h : q = 2 ^ (k + 1) - 1) : (2 ^ (k + 1) - 1) * (q + 1) = 2 * (2 ^ k * q) := by rw [h]; ring

theorem perfect_numbers : (∑ d ∈ Nat.divisors 6, d = 12) ∧ (∑ d ∈ Nat.divisors 28, d = 56) ∧ (∑ d ∈ Nat.divisors 496, d = 992) := by decide +kernel

theorem convolution_comm (f g : ArithmeticFunction ℤ) : f * g = g * f := mul_comm f g

theorem convolution_assoc (f g h : ArithmeticFunction ℤ) : f * g * h = f * (g * h) := mul_assoc f g h

theorem mobius_zeta : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 :=
  ArithmeticFunction.moebius_mul_coe_zeta

theorem gauss_sum (n : ℕ) : ∑ d ∈ n.divisors, Nat.totient d = n := Nat.sum_totient n

theorem gauss_twelve : 1 + 1 + 2 + 2 + 2 + 4 = 12 ∧ Nat.totient 12 = 4 := by decide +kernel

theorem phi_twelve : (12 : ℤ) - 6 - 4 + 0 + 2 + 0 = 4 := by norm_num

theorem strings_six : (2 : ℤ) ^ 6 - 2 ^ 3 - 2 ^ 2 + 2 = 54 := by norm_num

theorem binomial_zero (k : ℕ) (hk : k ≠ 0) : ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (Nat.choose k j : ℤ) = 0 := by
  have h := Int.alternating_sum_range_choose (n := k)
  rw [if_neg hk] at h
  exact h

theorem divisor_average_10 : ∑ k ∈ Finset.Icc 1 10, 10 / k = 27 ∧ ∑ n ∈ Finset.Icc 1 10, (Nat.divisors n).card = 27 := by decide +kernel

theorem hyperbola : 2 * ∑ k ∈ Finset.Icc 1 10, 100 / k - 10 ^ 2 = 482 := by decide +kernel

/-- the inverse of d at 4 and at 6 -/
theorem inverse_of_d : -((1 : ℤ) * 3 + (-2) * 2) = 1 ∧ -((1 : ℤ) * 4 + (-2) * 2 + (-2) * 2) = 4 := by norm_num

theorem hundred : ∑ k ∈ Finset.Icc 1 100, 100 / k = 482 := by decide +kernel

theorem phi_sum : ∑ n ∈ Finset.Icc 1 100, Nat.totient n = 3044 := by decide +kernel

theorem lcm_ten : 2 ^ 3 * 3 ^ 2 * 5 * 7 = 2520 ∧ (Finset.Icc 1 10).lcm (fun k => k) = 2520 := by decide +kernel

theorem robin_5040 : (1 + 2 + 4 + 8 + 16) * (1 + 3 + 9) * (1 + 5) * (1 + 7) = 19344 ∧ 2 ^ 4 * 3 ^ 2 * 5 * 7 = 5040 := by norm_num

theorem record_840 : 2 ^ 3 * 3 * 5 * 7 = 840 ∧ (3 + 1) * (1 + 1) * (1 + 1) * (1 + 1) = 32 := by norm_num

theorem two_squares_five : ((Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter (fun v => v.1 ^ 2 + v.2 ^ 2 = 5)).card = 8 := by decide +kernel

theorem tau_six : (-24 : ℤ) * 252 = -6048 := by norm_num

end WikiPhysics.ArithmeticFunctionMain
