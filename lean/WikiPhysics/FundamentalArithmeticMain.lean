import Mathlib

/-!
# Fundamental theorem of arithmetic — המשפט היסודי של האריתמטיקה

* `existence`, `uniqueness`: every n ≠ 0 is the product of its list of prime factors, and any list of primes with product n is a
  permutation of that list (Mathlib). `euclid_lemma`; `bezout_step`: the step from px + ay = 1.
* `zermelo_step`: pa − pb = (q − p)b when pa = qb.
* `hilbert_693`, `hilbert_primes`: 693 = 9·77 = 21·33, and none of the four factors splits inside the numbers 4k + 1.
* `six_two_ways`, `norm_not_two_three`: the failure in ℤ[√−5]; `gaussian_five`: the factorisations of 5 in ℤ[i] differ by a unit.
* `divisors_360`, `gcd_lcm`, `gcd_mul_lcm`, `trailing_zeros`, `phi_1200`, `factor_1200`: the worked examples; `root_irrational`.

Pure mathematics, so no experimental axiom. **Not proved here:** the ideal factorisation in ℤ[√−5], the Euler product, running times of factoring methods.
-/

namespace WikiPhysics.FundamentalArithmeticMain

theorem existence (n : ℕ) (h : n ≠ 0) : (∀ p ∈ n.primeFactorsList, p.Prime) ∧ n.primeFactorsList.prod = n :=
  ⟨fun _ hp => Nat.prime_of_mem_primeFactorsList hp, Nat.prod_primeFactorsList h⟩

theorem uniqueness (n : ℕ) (l : List ℕ) (h1 : l.prod = n) (h2 : ∀ p ∈ l, p.Prime) : l.Perm n.primeFactorsList :=
  Nat.primeFactorsList_unique h1 h2

theorem euclid_lemma (p a b : ℕ) (hp : p.Prime) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := (Nat.Prime.dvd_mul hp).mp h

theorem bezout_step (p a b x y : ℤ) (h : p * x + a * y = 1) (hd : p ∣ a * b) : p ∣ b := by
  obtain ⟨k, hk⟩ := hd
  exact ⟨b * x + k * y, by linear_combination (-b) * h + y * hk⟩

theorem zermelo_step (p q a b : ℤ) (h : p * a = q * b) : p * (a - b) = (q - p) * b := by linear_combination h

theorem hilbert_693 : 9 * 77 = 693 ∧ 21 * 33 = 693 ∧ 9 % 4 = 1 ∧ 77 % 4 = 1 ∧ 21 % 4 = 1 ∧ 33 % 4 = 1 := by decide

theorem hilbert_primes : ∀ n ∈ ({9, 21, 33, 77} : Finset ℕ), ∀ a ∈ Finset.Icc 2 (n - 1), a ∣ n → ¬ (a % 4 = 1 ∧ (n / a) % 4 = 1) := by
  decide

theorem six_two_ways (s : ℂ) (h : s ^ 2 = -5) : (1 + s) * (1 - s) = 6 := by linear_combination -h

theorem norm_not_two_three (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 2 ∧ a ^ 2 + 5 * b ^ 2 ≠ 3 := by
  have key : ∀ x y : ZMod 5, x ^ 2 + 5 * y ^ 2 ≠ 2 ∧ x ^ 2 + 5 * y ^ 2 ≠ 3 := by decide
  constructor
  · intro h; apply (key a b).1; exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h
  · intro h; apply (key a b).2; exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h

theorem gaussian_five : (2 + Complex.I) * (2 - Complex.I) = 5 ∧ (1 + 2 * Complex.I) = Complex.I * (2 - Complex.I) := by
  constructor
  · linear_combination (-1 : ℂ) * Complex.I_sq
  · linear_combination Complex.I_sq

theorem factor_1200 : 1200 = 2 ^ 4 * 3 * 5 ^ 2 ∧ 30 * 40 = 1200 ∧ 12 * 100 = 1200 := by norm_num

theorem divisors_360 : (Nat.divisors 360).card = 24 ∧ 360 = 2 ^ 3 * 3 ^ 2 * 5 := by decide +kernel

theorem gcd_lcm : Nat.gcd 360 84 = 12 ∧ Nat.lcm 360 84 = 2520 := by decide +kernel

theorem gcd_mul_lcm (a b : ℕ) : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b

theorem trailing_zeros : 100 / 5 + 100 / 25 = 24 ∧ 100 / 2 + 100 / 4 + 100 / 8 + 100 / 16 + 100 / 32 + 100 / 64 = 97 := by norm_num

theorem trailing_zeros_direct : 10 ^ 24 ∣ Nat.factorial 100 ∧ ¬ 10 ^ 25 ∣ Nat.factorial 100 := by decide +kernel

theorem phi_1200 : Nat.totient 1200 = 320 := by decide +kernel

/-- a k-th root of an integer that is rational is an integer -/
theorem root_irrational (x : ℚ) (k : ℕ) (n : ℤ) (hk : 0 < k) (h : x ^ k = n) : ∃ m : ℤ, x = m := by
  have hi : IsIntegral ℤ x := by
    refine IsIntegral.of_pow hk ?_
    rw [h]; exact isIntegral_algebraMap
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨m, by simpa using hm.symm⟩

end WikiPhysics.FundamentalArithmeticMain
