import Mathlib

/-!
# Composite number — מספר פריק

* `small_divisor`: a composite n has a divisor a with 1 < a and a² ≤ n. `has_prime_divisor`.
* `factorial_run`: n! + k is divisible by k for 2 ≤ k ≤ n. `mersenne_composite`: 2^a − 1 divides 2^{ab} − 1.
* `fermat_witness`: if a^{n−1} ≢ 1 modulo n for some a coprime to n, then n is not prime; applied to 91 without using a factor.
* `miller_rabin_561`, `pollard_rho_8051`, `divisor_count_360`, `amicable`, `euler_fermat_number` and the other numerical examples.
* `composites_up_to_36`: there are 24 composite numbers up to 36, and 74 up to 100.
* `two_composites`: every n > 11 is a sum of two composite numbers.

Pure mathematics, so no experimental axiom. **Not proved here:** the density of composites, the 3/4 bound of the Miller–Rabin test, statements
about the difficulty of factoring.
-/

namespace WikiPhysics.CompositeNumberMain

/-- n is a product of two smaller factors -/
def Composite (n : ℕ) : Prop := ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = n

theorem small_divisor (n : ℕ) (h : Composite n) : ∃ a, 1 < a ∧ a ∣ n ∧ a ^ 2 ≤ n := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  rcases Nat.le_total a b with h1 | h1
  · exact ⟨a, ha, ⟨b, hab.symm⟩, by rw [← hab, sq]; exact Nat.mul_le_mul_left a h1⟩
  · exact ⟨b, hb, ⟨a, by rw [← hab, Nat.mul_comm]⟩, by rw [← hab, sq]; exact Nat.mul_le_mul_right b h1⟩

theorem has_prime_divisor (n : ℕ) (h : 2 ≤ n) : ∃ p, p.Prime ∧ p ∣ n := Nat.exists_prime_and_dvd (by omega)

theorem factorial_run (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) : k ∣ n.factorial + k :=
  dvd_add (Nat.dvd_factorial h1 h2) dvd_rfl

theorem mersenne_composite (a b : ℕ) : (2 ^ a - 1 : ℤ) ∣ 2 ^ (a * b) - 1 := by
  have h := sub_dvd_pow_sub_pow ((2 : ℤ) ^ a) 1 b
  rwa [one_pow, ← pow_mul] at h

/-- a witness proves compositeness without producing a factor -/
theorem fermat_witness (n a : ℕ) (hc : a.Coprime n) (h : a ^ (n - 1) % n ≠ 1 % n) : ¬ n.Prime := by
  intro hp
  have h1 := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at h1
  exact h h1

theorem ninety_one_not_prime : ¬ Nat.Prime 91 := fermat_witness 91 2 (by norm_num) (by norm_num)

theorem ninety_one_liar : 3 ^ 90 % 91 = 1 ∧ 2 ^ 90 % 91 = 64 ∧ 91 = 7 * 13 := by norm_num

theorem miller_rabin_561 : 2 ^ 35 % 561 = 263 ∧ 263 ^ 2 % 561 = 166 ∧ 166 ^ 2 % 561 = 67 ∧ 67 ^ 2 % 561 = 1 ∧
    Nat.gcd 66 561 = 33 ∧ 561 = 3 * 11 * 17 := by norm_num

theorem pollard_rho_8051 : (2 ^ 2 + 1) % 8051 = 5 ∧ (5 ^ 2 + 1) % 8051 = 26 ∧ (26 ^ 2 + 1) % 8051 = 677 ∧
    (677 ^ 2 + 1) % 8051 = 7474 ∧ (7474 ^ 2 + 1) % 8051 = 2839 ∧ (2839 ^ 2 + 1) % 8051 = 871 ∧
    Nat.gcd (871 - 677) 8051 = 97 ∧ 97 * 83 = 8051 := by norm_num

theorem divisor_count_360 : 360 = 2 ^ 3 * 3 ^ 2 * 5 ∧ (Nat.divisors 360).card = 24 := by
  constructor
  · norm_num
  · decide +kernel

theorem amicable : (∑ d ∈ Nat.properDivisors 220, d) = 284 ∧ (∑ d ∈ Nat.properDivisors 284, d) = 220 := by decide +kernel

theorem perfect_28 : (∑ d ∈ Nat.properDivisors 28, d) = 28 := by decide +kernel

theorem composites_up_to_36 :
    ((Finset.Icc 2 36).filter (fun n => ∃ d ∈ Finset.Icc 2 6, d < n ∧ n % d = 0)).card = 24 ∧
    ((Finset.Icc 2 100).filter (fun n => ∃ d ∈ Finset.Icc 2 10, d < n ∧ n % d = 0)).card = 74 := by decide +kernel

theorem small_primes : Nat.Prime 223 ∧ 221 = 13 * 17 := by norm_num

theorem mersenne_examples : 2 ^ 15 - 1 = 7 * 31 * 151 ∧ 2 ^ 11 - 1 = 23 * 89 := by norm_num

theorem euler_fermat_number : 2 ^ 32 + 1 = 641 * 6700417 := by norm_num

theorem two_composites (n : ℕ) (h : 11 < n) : ∃ a b, Composite a ∧ Composite b ∧ a + b = n := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨4, n - 4, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, k - 2, by norm_num, by omega, by omega⟩, by omega⟩
  · exact ⟨9, n - 9, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, k - 4, by norm_num, by omega, by omega⟩, by omega⟩

end WikiPhysics.CompositeNumberMain
