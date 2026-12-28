import Mathlib

/-!
# Jacobi symbol — סימן יעקובי

No experimental axiom: everything here is pure number theory.

* `half_product`: the lemma (rs − 1)/2 ≡ (r − 1)/2 + (s − 1)/2 (mod 2), written for r = 2a+1, s = 2b+1;
  `eighth_product`: (r² − 1)(s² − 1) is divisible by 64.
* `reciprocity`, `numerator_mul`, `numerator_mod`: the laws, taken from Mathlib.
* `two_fifteen` and `two_not_square`: the symbol (2/15) is 1 although 2 is not a square modulo 15.
* `worked`: (1001/9907) = −1; `minus_one_not_square`: hence 1001 is not a square modulo 9907.
* `ninety_one_composite`, `nine_lies`: the primality examples.
* `lucas_step`, `mersenne_31`: the invariant used to detect hardware errors. `goldwasser_micali`: the encryption example.
-/

namespace WikiPhysics.JacobiSymbolBasics

theorem half_product (a b : ℤ) : ((2 * a + 1) * (2 * b + 1) - 1) = 2 * (a + b) + 4 * (a * b) := by ring

theorem eighth_product (a b : ℤ) : (64 : ℤ) ∣ ((2 * a + 1) ^ 2 - 1) * ((2 * b + 1) ^ 2 - 1) := by
  obtain ⟨k, hk⟩ := (Int.even_mul_succ_self a)
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self b)
  refine ⟨k * m, ?_⟩
  have h1 : (2 * a + 1) ^ 2 - 1 = 4 * (a * (a + 1)) := by ring
  have h2 : (2 * b + 1) ^ 2 - 1 = 4 * (b * (b + 1)) := by ring
  rw [h1, h2, hk, hm]; ring

theorem reciprocity {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    jacobiSym m n = (-1) ^ (m / 2 * (n / 2)) * jacobiSym n m := jacobiSym.quadratic_reciprocity hm hn

theorem numerator_mul (a b : ℤ) (n : ℕ) : jacobiSym (a * b) n = jacobiSym a n * jacobiSym b n := jacobiSym.mul_left a b n

theorem numerator_mod (a : ℤ) (n : ℕ) : jacobiSym a n = jacobiSym (a % n) n := jacobiSym.mod_left a n

theorem two_fifteen : jacobiSym 2 15 = 1 := by norm_num

theorem two_not_square : ¬ ∃ x : ZMod 15, x ^ 2 = 2 := by decide

theorem squares_15 : ((Finset.range 15).filter fun a => a % 3 ≠ 0 ∧ a % 5 ≠ 0 ∧ ∃ x ∈ Finset.range 15, x ^ 2 % 15 = a).card = 2 := by
  decide +kernel

theorem worked : jacobiSym 1001 9907 = -1 := by norm_num

theorem minus_one_not_square : ¬ IsSquare ((1001 : ℤ) : ZMod 9907) := ZMod.nonsquare_of_jacobiSym_eq_neg_one worked

theorem ninety_one_composite : jacobiSym 2 91 = -1 ∧ 2 ^ 45 % 91 = 57 := by
  constructor
  · norm_num
  · norm_num

theorem nine_lies : jacobiSym 9 91 = 1 ∧ 9 ^ 45 % 91 = 1 := by
  constructor
  · norm_num
  · norm_num

/-- s_{i+1} − 2 = (s_i − 2)(s_i + 2), and s_i + 2 is the previous square -/
theorem lucas_step (s : ℤ) : (s ^ 2 - 2) ^ 2 - 2 - 2 = ((s ^ 2 - 2) - 2) * s ^ 2 := by ring

theorem mersenne_31 : jacobiSym 12 31 = -1 ∧ jacobiSym 6 31 = -1 ∧ jacobiSym 29 31 = -1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem goldwasser_micali : jacobiSym 23 77 = 1 ∧ jacobiSym 61 77 = 1 ∧ jacobiSym 23 7 = 1 ∧ jacobiSym 61 7 = -1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.JacobiSymbolBasics
