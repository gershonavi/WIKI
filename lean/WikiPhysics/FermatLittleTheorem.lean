import Mathlib

/-!
# Fermat's little theorem — המשפט הקטן של פרמה

* `fermat_little`: a^p = a in ZMod p; `fermat_little_unit`: a^(p−1) = 1 for a ≠ 0; `euler_theorem`.
* `euler_sign`: a^((p−1)/2) = ±1 for an odd prime p and a ≠ 0; `minus_one_square`: −1 is a square mod p iff p % 4 ≠ 3.
* `mersenne_divisor`: a prime q ∣ 2^p − 1 (p prime) satisfies p ∣ q − 1.
* `korselt_561`: a^560 = 1 modulo 3, 11 and 17 for a ≠ 0, and 561 = 3·11·17.
* `rsa_one_prime`: m^(1 + k(p − 1)) = m in ZMod p.
* numbers: the reordering 3k mod 7, powers of 2 mod 11, 341, 561, 1/7, 2047, 641, 257, the p − 1 method.

Pure mathematics, so there is no experimental axiom. **Not proved here:** the bound 1/4 of the Miller–Rabin test and the infinitude of Carmichael numbers.
-/

namespace WikiPhysics.FermatLittleTheorem

theorem fermat_little (p : ℕ) [Fact p.Prime] (a : ZMod p) : a ^ p = a := ZMod.pow_card a

theorem fermat_little_unit (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha

theorem euler_theorem (n a : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h

theorem sq_one (p : ℕ) [Fact p.Prime] (b : ZMod p) (hb : b ^ 2 = 1) : b = 1 ∨ b = -1 := by
  have h1 : (b - 1) * (b + 1) = 0 := by linear_combination hb
  rcases mul_eq_zero.mp h1 with h3 | h3
  · left; linear_combination h3
  · right; linear_combination h3

theorem euler_sign (p : ℕ) [Fact p.Prime] (h2 : p % 2 = 1) (a : ZMod p) (ha : a ≠ 0) :
    a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1 := by
  have h := fermat_little_unit p a ha
  have e : p - 1 = (p - 1) / 2 * 2 := by omega
  rw [e, pow_mul] at h
  exact sq_one p _ h

theorem minus_one_square (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff

theorem mersenne_divisor (p q : ℕ) (hp : p.Prime) [hq : Fact q.Prime] (h : (2 : ZMod q) ^ p = 1) (h1 : (2 : ZMod q) ≠ 1) (h0 : (2 : ZMod q) ≠ 0) :
    p ∣ q - 1 := by
  have h3 : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h
  have h4 : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp h3 with h5 | h5
    · exact absurd (orderOf_eq_one_iff.mp h5) h1
    · exact h5
  rw [← h4]
  exact orderOf_dvd_of_pow_eq_one (fermat_little_unit q 2 h0)

theorem korselt_561 : (561 : ℕ) = 3 * 11 * 17 ∧ 560 % 2 = 0 ∧ 560 % 10 = 0 ∧ 560 % 16 = 0 ∧
    (∀ a : ZMod 3, a ≠ 0 → (a ^ 2) ^ 280 = 1) ∧ (∀ a : ZMod 11, a ≠ 0 → a ^ 10 = 1) ∧ (∀ a : ZMod 17, a ≠ 0 → a ^ 16 = 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by decide, by decide⟩
  intro a ha
  have h : ∀ b : ZMod 3, b ≠ 0 → b ^ 2 = 1 := by decide
  rw [h a ha, one_pow]

theorem rsa_one_prime (p k : ℕ) [Fact p.Prime] (m : ZMod p) : m ^ (1 + (p - 1) * k) = m := by
  by_cases h : m = 0
  · subst h
    rw [pow_add, pow_one, zero_mul]
  · rw [pow_add, pow_one, pow_mul, fermat_little_unit p m h, one_pow, mul_one]

theorem reorder_7 : [3 * 1 % 7, 3 * 2 % 7, 3 * 3 % 7, 3 * 4 % 7, 3 * 5 % 7, 3 * 6 % 7] = [3, 6, 2, 5, 1, 4] := by decide

theorem powers_11 : (List.range 10).map (fun k => 2 ^ (k + 1) % 11) = [2, 4, 8, 5, 10, 9, 7, 3, 6, 1] := by decide

theorem hundred : 3 ^ 100 % 13 = 3 ∧ 7 ^ 11 % 13 = 2 ∧ 7 ^ 100 % 10 = 1 := by norm_num

theorem repeating : (999999 : ℕ) = 7 * 142857 ∧ 999999 = 13 * 76923 ∧ 999 = 37 * 27 := by norm_num

theorem mersenne_examples : (2 : ℕ) ^ 11 - 1 = 23 * 89 ∧ (2 ^ 37 - 1 : ℕ) % 223 = 0 ∧ (2 : ℕ) ^ 32 + 1 = 641 * 6700417 := by norm_num

theorem pseudo_341 : (341 : ℕ) = 11 * 31 ∧ 2 ^ 10 = 3 * 341 + 1 ∧ (3 ^ 170) ^ 2 % 341 = 56 := by norm_num

theorem miller_561 : 2 ^ 35 % 561 = 263 ∧ 263 ^ 2 % 561 = 166 ∧ 166 ^ 2 % 561 = 67 ∧ 67 ^ 2 % 561 = 1 := by norm_num

theorem lehmer_257 : 3 ^ 128 % 257 = 256 ∧ 3 ^ 256 % 257 = 1 := by norm_num

theorem two_mod_23 : 2 ^ 11 % 23 = 1 ∧ 5 ^ 2 % 23 = 2 := by norm_num

theorem p_minus_one : (10403 : ℕ) = 101 * 103 ∧ Nat.factorial 10 % 100 = 0 ∧ Nat.factorial 10 % 102 ≠ 0 := by
  norm_num [Nat.factorial]

end WikiPhysics.FermatLittleTheorem
