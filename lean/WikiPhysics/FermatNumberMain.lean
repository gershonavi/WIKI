import Mathlib

/-!
# Fermat number — מספר פרמה

* `product_identity`: F₀F₁⋯F_{n−1} = F_n − 2, stated as ∏ F_k + 2 = F_n; `coprime_step`: a common divisor of F_n and of the product divides 2.
* `odd_exponent`: (x + 1) ∣ x^b + 1 for odd b; `euler_641`, `factor_F5`, `factor_F6`, `without_division`.
* `pepin_17`, `pepin_257`: 3^{(F−1)/2} modulo F; `primes`: F₀ … F₄ are prime.
* `euler_candidates`: among 129, 257, 385, 513, 641 only 257 and 641 are prime; `base_two`: the base-2 test passes for F₅.
* `pentagon`; `gauss_period`: u² + u = 4 has the root (−1+√17)/2; `polygons`: ∏ of the five primes is 2³² − 1.

Pure mathematics, so no experimental axiom. **Not proved here:** the form k·2^{n+2} + 1 of the divisors in general, Pépin's theorem, the theorem of
Gauss and Wantzel, the status of large Fermat numbers (quoted).
-/

namespace WikiPhysics.FermatNumberMain

def F (n : ℕ) : ℕ := 2 ^ 2 ^ n + 1

theorem product_identity (n : ℕ) : (∏ k ∈ Finset.range n, (F k : ℤ)) = (F n : ℤ) - 2 := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    unfold F
    push_cast
    rw [pow_succ 2 n, pow_mul]
    ring

theorem coprime_step (d a b : ℤ) (h1 : d ∣ a) (h2 : d ∣ a * b + 2) : d ∣ 2 := by
  have : d ∣ a * b := Dvd.dvd.mul_right h1 b
  exact (dvd_add_right this).mp h2

theorem odd_exponent (x : ℤ) (b : ℕ) (hb : Odd b) : x + 1 ∣ x ^ b + 1 := by
  have h := hb.add_dvd_pow_add_pow x 1
  simpa using h

theorem primes : (F 0).Prime ∧ (F 1).Prime ∧ (F 2).Prime ∧ (F 3).Prime ∧ (F 4).Prime := by
  unfold F; norm_num

theorem factor_F5 : F 5 = 641 * 6700417 := by unfold F; norm_num

theorem factor_F6 : F 6 = 274177 * 67280421310721 ∧ 274177 = 1071 * 256 + 1 := by unfold F; norm_num

theorem without_division : (641 : ℤ) = 5 * 2 ^ 7 + 1 ∧ (641 : ℤ) = 5 ^ 4 + 2 ^ 4 ∧ (641 : ℤ) ∣ 2 ^ 32 + 1 := by norm_num

theorem euler_candidates : ¬ Nat.Prime 129 ∧ Nat.Prime 257 ∧ ¬ Nat.Prime 385 ∧ ¬ Nat.Prime 513 ∧ Nat.Prime 641 ∧ ¬ 257 ∣ F 5 := by
  unfold F; norm_num

theorem pepin_17 : 3 ^ 8 % 17 = 16 := by norm_num

theorem pepin_257 : 3 ^ 128 % 257 = 256 := by norm_num

theorem base_two : (2 ^ 64) % F 5 = 1 ∧ (F 5 - 1) % 64 = 0 := by unfold F; norm_num

theorem pentagon : ((-1 + Real.sqrt 5) / 2) ^ 2 + (-1 + Real.sqrt 5) / 2 = 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h / 4

theorem gauss_period : ((-1 + Real.sqrt 17) / 2) ^ 2 + (-1 + Real.sqrt 17) / 2 = 4 := by
  have h : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  linear_combination h / 4

theorem squares_mod_17 : (Finset.Icc 1 16).image (fun x => x ^ 2 % 17) = {1, 2, 4, 8, 9, 13, 15, 16} := by decide

theorem polygons : 3 * 5 * 17 * 257 * 65537 = 2 ^ 32 - 1 ∧ 2 ^ 5 - 1 = 31 := by norm_num

end WikiPhysics.FermatNumberMain
