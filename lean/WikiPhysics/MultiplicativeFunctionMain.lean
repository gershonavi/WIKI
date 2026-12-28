import Mathlib

/-!
# Multiplicative function — פונקציה כפלית

General facts (Mathlib): `conv_mult` (Dirichlet convolution of multiplicative functions), `phi_mult`, `divisors_mult`,
`divisor_sum_mult`, `phi_sum`, `determined_by_prime_powers`.
* `values_360`: d = 24, σ = 1170, φ = 96; `not_completely`: d(4) ≠ d(2)²; `square_roots_of_one`: 16 solutions of x² = 1 modulo 360.
* `phi_twelve`: 12 − 6 − 4 + 2 = 4; `phi_sum_100`: Σ_{n≤100} φ(n) = 3044; `divisor_sum_100`: Σ d(n) = 482.
* `two_squares_65`: sixteen representations; `tau_values`: the relations between τ(2), τ(3), τ(4), τ(6).
* `gcd_sum_360`: Σ gcd(k,360) = 3780; `inverse_of_d`.
* `liouville_factor`: 1/(1+u) = (1−u)/(1−u²); `euclid_euler_step`: the step c(2^k − 1) + c = 2^k c; `perfect_numbers`.

Pure mathematics, so no experimental axiom. **Not proved here:** the Euler product for a general f, the asymptotic averages, the multiplicativity
of τ in general, the theorem of Erdős.
-/

namespace WikiPhysics.MultiplicativeFunctionMain

open ArithmeticFunction

theorem conv_mult (f g : ArithmeticFunction ℤ) (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) : (f * g).IsMultiplicative :=
  hf.mul hg

theorem determined_by_prime_powers (f g : ArithmeticFunction ℤ) (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) :
    f = g ↔ ∀ p i : ℕ, Nat.Prime p → f (p ^ i) = g (p ^ i) := hf.eq_iff_eq_on_prime_powers f g hg

theorem phi_mult (m n : ℕ) (h : m.Coprime n) : Nat.totient (m * n) = Nat.totient m * Nat.totient n := Nat.totient_mul h

theorem divisors_mult (m n : ℕ) (h : m.Coprime n) : (m * n).divisors.card = m.divisors.card * n.divisors.card :=
  Nat.Coprime.card_divisors_mul h

theorem divisor_sum_mult (m n : ℕ) (h : m.Coprime n) : ∑ d ∈ (m * n).divisors, d = (∑ d ∈ m.divisors, d) * ∑ d ∈ n.divisors, d :=
  Nat.Coprime.sum_divisors_mul h

theorem phi_sum (n : ℕ) : ∑ d ∈ n.divisors, Nat.totient d = n := Nat.sum_totient n

theorem values_360 : (Nat.divisors 360).card = 24 ∧ ∑ d ∈ Nat.divisors 360, d = 1170 ∧ Nat.totient 360 = 96 := by decide +kernel

theorem not_completely : (Nat.divisors 4).card ≠ (Nat.divisors 2).card * (Nat.divisors 2).card := by decide

theorem square_roots_of_one : ((Finset.range 360).filter (fun x => x ^ 2 % 360 = 1)).card = 16 := by decide +kernel

theorem phi_twelve : (12 : ℤ) - 6 - 4 + 2 = 4 ∧ Nat.totient 12 = 4 := by decide

theorem phi_sum_100 : ∑ n ∈ Finset.Icc 1 100, Nat.totient n = 3044 := by decide +kernel

theorem divisor_sum_100 : ∑ n ∈ Finset.Icc 1 100, 100 / n = 482 := by decide +kernel

theorem two_squares_65 : ((Finset.Icc (-8 : ℤ) 8 ×ˢ Finset.Icc (-8 : ℤ) 8).filter (fun v => v.1 ^ 2 + v.2 ^ 2 = 65)).card = 16 := by
  decide +kernel

theorem gcd_sum_360 : ∑ k ∈ Finset.Icc 1 360, Nat.gcd k 360 = 3780 ∧ (3 * 4 + 8) * (2 * 3 * 2 + 9) * (4 + 5) = 3780 := by decide +kernel

/-- the inverse of d on powers of one prime: 1, −2, 1, 0 -/
theorem inverse_of_d : 2 * 1 + (-2 : ℤ) = 0 ∧ 3 * 1 + 2 * (-2 : ℤ) + 1 = 0 ∧ 4 * 1 + 3 * (-2 : ℤ) + 2 * 1 + 0 = 0 := by norm_num

theorem squares_360 : ((Finset.range 360).image (fun x => x ^ 2 % 360)).card = 36 := by decide +kernel

theorem tau_values : (-24 : ℤ) * 252 = -6048 ∧ (-24 : ℤ) ^ 2 - 2 ^ 11 = -1472 := by norm_num

theorem liouville_factor (u : ℝ) (h1 : 1 + u ≠ 0) (h2 : 1 - u ≠ 0) : 1 / (1 + u) = (1 - u) / (1 - u ^ 2) := by
  have h3 : 1 - u ^ 2 ≠ 0 := by
    have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [this]; exact mul_ne_zero h2 h1
  rw [div_eq_div_iff h1 h3]; ring

theorem prime_power_sum (p a : ℕ) : (∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i) * ((p : ℤ) - 1) = (p : ℤ) ^ (a + 1) - 1 :=
  geom_sum_mul _ _

theorem euclid_euler_step (c k : ℤ) : (k - 1) * c + c = k * c := by ring

theorem perfect_numbers : ∀ n ∈ ({6, 28, 496} : Finset ℕ), ∑ d ∈ n.divisors, d = 2 * n := by decide +kernel

end WikiPhysics.MultiplicativeFunctionMain
