import WikiPhysics.Basic

/-!
# Characteristic (algebra) — מאפיין

* No experimental axiom: pure algebra.
* `seven_ones`, `twelve`: small cases. `char_zmod`: ℤ/n has characteristic n (Mathlib).
* `split`: in a field, (ab)·1 = 0 forces a·1 = 0 or b·1 = 0. `prime_or_zero`: the characteristic of a field is prime or zero.
* `binomial_divisible`, `dream_five`: the middle binomial coefficients. `fermat_seven`: x⁷ = x modulo 7.
* `field_of_four`: consequences of w² = w + 1 in characteristic 2. `boolean_two`: x² = x for all x gives 2x = 0.
* `triple_root`: x³ − 2 = (x − 2)³ in any commutative ring where 3 = 0.
-/

namespace WikiPhysics.RingCharacteristic

theorem seven_ones : (1 + 1 + 1 + 1 + 1 + 1 + 1 : ZMod 7) = 0 := by decide

theorem char_zmod (n : ℕ) : CharP (ZMod n) n := ZMod.charP n

theorem twelve : Nat.lcm 4 6 = 12 := by decide

theorem multiples (R : Type) [Ring R] (n : ℕ) (x : R) (h : (n : R) = 0) : (n : R) * x = 0 := by rw [h, zero_mul]

theorem split (K : Type) [Field K] (a b : ℕ) (h : ((a * b : ℕ) : K) = 0) : (a : K) = 0 ∨ (b : K) = 0 := by
  rw [Nat.cast_mul] at h
  exact mul_eq_zero.mp h

theorem prime_or_zero (K : Type) [Field K] (p : ℕ) [CharP K p] : Nat.Prime p ∨ p = 0 :=
  CharP.char_is_prime_or_zero K p

theorem zero_divisors_mod_six : (2 * 3 : ZMod 6) = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 := by decide

theorem inverses_mod_seven : (2 * 4 : ZMod 7) = 1 ∧ (3 * 5 : ZMod 7) = 1 ∧ (6 * 6 : ZMod 7) = 1 := by decide

theorem binomial_divisible (p k : ℕ) (hp : p.Prime) (h0 : k ≠ 0) (hk : k < p) : p ∣ p.choose k :=
  hp.dvd_choose_self h0 hk

theorem dream_five : ∀ x y : ZMod 5, (x + y) ^ 5 = x ^ 5 + y ^ 5 := by decide

theorem dream_fails_four : ¬ ∀ x y : ZMod 4, (x + y) ^ 4 = x ^ 4 + y ^ 4 ∧ (x + y) ^ 2 = x ^ 2 + y ^ 2 := by decide

theorem fermat_seven : ∀ x : ZMod 7, x ^ 7 = x := by decide

theorem field_of_four (R : Type) [CommRing R] (w : R) (h2 : (2 : R) = 0) (hw : w ^ 2 = w + 1) :
    w * (w + 1) = 1 ∧ (w + 1) ^ 2 = w ∧ w ^ 3 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hw + w * h2
  · linear_combination hw + (w + 1) * h2
  · linear_combination (w + 1) * hw + w * h2

theorem four_roots (R : Type) [CommRing R] (x : R) : x ^ 4 - x = x * (x - 1) * (x ^ 2 + x + 1) := by ring

theorem power_sums : (∑ x : ZMod 5, x ^ 2) = 0 ∧ (∑ x : ZMod 5, x ^ 4) = -1 := by decide

theorem no_root_in_two : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide

theorem boolean_two (R : Type) [CommRing R] (h : ∀ x : R, x ^ 2 = x) (x : R) : 2 * x = 0 := by
  have h1 := h (x + x)
  have h2 := h x
  linear_combination h1 - 4 * h2

theorem triple_root (R : Type) [CommRing R] (h3 : (3 : R) = 0) (x : R) : x ^ 3 - 2 = (x - 2) ^ 3 := by
  linear_combination (2 * x ^ 2 - 4 * x + 2) * h3

theorem squares_mod_three : ∀ x y : ZMod 3, x ^ 2 ≠ 3 * y + 2 := by decide

end WikiPhysics.RingCharacteristic
