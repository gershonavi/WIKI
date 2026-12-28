import Mathlib

/-!
# Modular arithmetic — חשבון מודולרי

* `congruence_add`, `congruence_mul`, `congruence_pow`: congruence is compatible with +, ·, powers.
* `cancel`, `cancel_fails`, `unit_iff`: cancellation needs gcd(c, n) = 1; a class is invertible iff it is coprime to n.
* `digit_sum_nine`: 10^k ≡ 1 (mod 9).
* `crt`: existence for two coprime moduli; `crt_example`.
* `fermat`, `euler`, `wilson`: the classical theorems (Mathlib's proofs, restated).
* `no_two_squares`: a number ≡ 3 (mod 4) is not a sum of two squares.
* `isbn10_transposition`: exchanging two different digits always changes the ISBN-10 sum modulo 11.
* the numerical examples of the article, including the small RSA example.

Pure mathematics, so no experimental axiom.
-/

namespace WikiPhysics.ModularArithmeticMain

theorem congruence_add (n a a' b b' : ℤ) (h1 : n ∣ a - a') (h2 : n ∣ b - b') : n ∣ (a + b) - (a' + b') := by
  have := dvd_add h1 h2
  convert this using 1; ring

theorem congruence_mul (n a a' b b' : ℤ) (h1 : n ∣ a - a') (h2 : n ∣ b - b') : n ∣ a * b - a' * b' := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨a' * m + b' * k + k * m * n, by
    have ha : a = a' + n * k := by linarith
    have hb : b = b' + n * m := by linarith
    rw [ha, hb]; ring⟩

theorem congruence_pow (n a b k : ℕ) (h : a ≡ b [MOD n]) : a ^ k ≡ b ^ k [MOD n] := h.pow k

theorem cancel (n c a b : ℤ) (hc : IsCoprime n c) (h : n ∣ c * a - c * b) : n ∣ a - b := by
  rw [← mul_sub] at h
  exact hc.dvd_of_dvd_mul_left h

theorem cancel_fails : (2 * 4 ≡ 2 * 1 [MOD 6]) ∧ ¬ (4 ≡ 1 [MOD 6]) := by decide

theorem unit_iff (a n : ℕ) : IsUnit (a : ZMod n) ↔ a.Coprime n := ZMod.isUnit_iff_coprime a n

theorem digit_sum_nine (k : ℕ) : 10 ^ k ≡ 1 [MOD 9] := by
  have h : 10 ≡ 1 [MOD 9] := by decide
  simpa using h.pow k

theorem crt (m n a b : ℕ) (h : m.Coprime n) : ∃ x, x ≡ a [MOD m] ∧ x ≡ b [MOD n] :=
  ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem crt_example : 53 % 20 = 13 ∧ 13 % 4 = 1 ∧ 13 % 5 = 3 := by norm_num

theorem fermat (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha

theorem euler (a n : ℕ) (h : a.Coprime n) : a ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h

theorem wilson (p : ℕ) [Fact p.Prime] : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p

/-- squares are 0 or 1 modulo 4 -/
theorem square_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; rw [hk, show (k + k) ^ 2 = 4 * k ^ 2 by ring]; omega
  · right; rw [hk, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega

theorem no_two_squares (n x y : ℤ) (hn : n % 4 = 3) : x ^ 2 + y ^ 2 ≠ n := by
  intro h
  rcases square_mod_four x with h1 | h1 <;> rcases square_mod_four y with h2 | h2 <;> omega

theorem no_two_squares_2027 (x y : ℤ) : x ^ 2 + y ^ 2 ≠ 2027 := no_two_squares 2027 x y (by norm_num)

/-- weights i ≠ j, digits a ≠ b: exchanging them changes the sum by (i − j)(a − b), never 0 modulo 11 -/
theorem isbn10_transposition : ∀ i j a b : ZMod 11, i ≠ j → a ≠ b → i * a + j * b ≠ i * b + j * a := by
  intro i j a b hij hab h
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h1 : (i - j) * (a - b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hij (sub_eq_zero.mp h2)
  · exact hab (sub_eq_zero.mp h2)

theorem numerical_examples :
    38 * 271 % 7 = 1 ∧ 7 * 15 % 26 = 1 ∧ 6 * 4 % 10 = 4 ∧ 6 * 9 % 10 = 4 ∧ 7 ^ 13 % 11 = 2 ∧ 3 ^ 8 % 13 = 9 ∧
    918082 % 9 = 1 ∧ 918082 % 11 = 0 ∧ (78 + 19) % 7 = 6 := by norm_num

theorem last_digit : 7 ^ 2026 ≡ 9 [MOD 10] := by
  have h : 7 ^ 4 ≡ 1 [MOD 10] := by decide
  have h2 : (7 ^ 4) ^ 506 * 7 ^ 2 ≡ 1 ^ 506 * 7 ^ 2 [MOD 10] := (h.pow 506).mul_right _
  calc 7 ^ 2026 = (7 ^ 4) ^ 506 * 7 ^ 2 := by rw [← pow_mul, ← pow_add]
    _ ≡ 1 ^ 506 * 7 ^ 2 [MOD 10] := h2
    _ ≡ 9 [MOD 10] := by rw [one_pow]; decide

theorem rsa_example : 7 * 103 % 120 = 1 ∧ 9 ^ 7 % 143 = 48 ∧ 48 ^ 103 % 143 = 9 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.ModularArithmeticMain
