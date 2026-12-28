import Mathlib

/-!
# Chinese remainder theorem — משפט השאריות הסיני

* `existence`, `uniqueness`: the theorem for two coprime moduli; `ring_structure`: ℤ/mn ≅ ℤ/m × ℤ/n (Mathlib); `totient_multiplicative`.
* `riddle`, `riddle_unique`: 23 is the only number below 105 with remainders 2, 3, 2 modulo 3, 5, 7; `second_example`: 708.
* `construction`: a number that is 1 modulo m and 0 modulo n switches the remainders on and off.
* `non_coprime_necessary`, `non_coprime_examples`: the condition d ∣ a − b.
* `square_roots_of_one`, `minus_one_mod_65`, `idempotents_mod_15`, `big_product`, `radar`, `calendar`, `sieve_share`.

Pure mathematics, so no experimental axiom.
-/

namespace WikiPhysics.ChineseRemainderMain

theorem existence (m n a b : ℕ) (h : m.Coprime n) : ∃ x, x ≡ a [MOD m] ∧ x ≡ b [MOD n] :=
  ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem uniqueness (m n x y : ℤ) (h : IsCoprime m n) (h1 : m ∣ x - y) (h2 : n ∣ x - y) : m * n ∣ x - y := h.mul_dvd h1 h2

theorem ring_structure (m n : ℕ) (h : m.Coprime n) : Nonempty (ZMod (m * n) ≃+* ZMod m × ZMod n) := ⟨ZMod.chineseRemainder h⟩

theorem totient_multiplicative (m n : ℕ) (h : m.Coprime n) : (m * n).totient = m.totient * n.totient := Nat.totient_mul h

/-- e₁ ≡ (1, 0) and e₂ ≡ (0, 1) give the solution a e₁ + b e₂ -/
theorem construction (m n a b e1 e2 : ℤ) (h1 : m ∣ e1 - 1) (h2 : n ∣ e1) (h3 : m ∣ e2) (h4 : n ∣ e2 - 1) :
    m ∣ (a * e1 + b * e2) - a ∧ n ∣ (a * e1 + b * e2) - b := by
  constructor
  · have h := dvd_add (h1.mul_left a) (h3.mul_left b)
    convert h using 1; ring
  · have h := dvd_add (h2.mul_left a) (h4.mul_left b)
    convert h using 1; ring

theorem riddle : (2 * 70 + 3 * 21 + 2 * 15) % 105 = 23 ∧ 23 % 3 = 2 ∧ 23 % 5 = 3 ∧ 23 % 7 = 2 := by norm_num

theorem riddle_unique : (Finset.range 105).filter (fun x => x % 3 = 2 ∧ x % 5 = 3 ∧ x % 7 = 2) = {23} := by decide +kernel

theorem second_example : (715 + 4 * 364 + 6 * 924) % 1001 = 708 ∧ 708 % 7 = 1 ∧ 708 % 11 = 4 ∧ 708 % 13 = 6 ∧
    715 % 7 = 1 ∧ 715 % 143 = 0 ∧ 364 % 11 = 1 ∧ 364 % 91 = 0 ∧ 924 % 13 = 1 ∧ 924 % 77 = 0 := by norm_num

theorem non_coprime_necessary (m n d x a b : ℤ) (hm : d ∣ m) (hn : d ∣ n) (h1 : m ∣ x - a) (h2 : n ∣ x - b) : d ∣ a - b := by
  have h := dvd_sub (hn.trans h2) (hm.trans h1)
  convert h using 1; ring

theorem non_coprime_examples : 14 % 6 = 2 ∧ 14 % 9 = 5 ∧ ∀ x ∈ Finset.range 12, ¬ (x % 4 = 1 ∧ x % 6 = 2) := by decide

theorem square_roots_of_one :
    (Finset.range 105).filter (fun x => x * x % 105 = 1) = {1, 29, 34, 41, 64, 71, 76, 104} := by decide +kernel

theorem minus_one_mod_65 : (Finset.range 65).filter (fun x => x * x % 65 = 64) = {8, 18, 47, 57} ∧
    (Finset.range 21).filter (fun x => x * x % 21 = 20) = ∅ := by
  constructor <;> decide +kernel

theorem idempotents_mod_15 : 6 * 6 % 15 = 6 ∧ 10 * 10 % 15 = 10 ∧ 6 * 10 % 15 = 0 ∧ (6 + 10) % 15 = 1 := by norm_num

theorem big_product : 1234 % 97 = 70 ∧ 1234 % 101 = 22 ∧ 1234 % 103 = 101 ∧ 567 % 97 = 82 ∧ 567 % 101 = 62 ∧ 567 % 103 = 52 ∧
    70 * 82 % 97 = 17 ∧ 22 * 62 % 101 = 51 ∧ 101 * 52 % 103 = 102 ∧
    1234 * 567 = 699678 ∧ 699678 % 97 = 17 ∧ 699678 % 101 = 51 ∧ 699678 % 103 = 102 ∧ 97 * 101 * 103 = 1009091 := by norm_num

theorem radar : (Finset.range 143).filter (fun x => x % 11 = 4 ∧ x % 13 = 6) = {136} := by decide +kernel

theorem calendar : Nat.lcm 10 12 = 60 ∧ ((Finset.range 60).image (fun k => (k % 10, k % 12))).card = 60 ∧
    ∀ k ∈ Finset.range 60, k % 10 % 2 = k % 12 % 2 := by decide +kernel

theorem sieve_share : (1 / 2 : ℚ) * (2 / 3) * (4 / 5) = 4 / 15 ∧
    ((Finset.range 30).filter (fun x => x % 2 ≠ 0 ∧ x % 3 ≠ 0 ∧ x % 5 ≠ 0)).card = 8 := by
  constructor
  · norm_num
  · decide

end WikiPhysics.ChineseRemainderMain
