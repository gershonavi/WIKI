import Mathlib

/-!
# Coprime integers — מספרים זרים

* `bezout_iff`: gcd(a, b) = 1 if and only if a x + b y = 1 has an integer solution; `bezout_35_22`, `jugs`.
* `euclid_lemma`, `coprime_mul`, `mul_dvd`: the three consequences, proved from Bézout's identity.
* `inverse_example`, `congruence_example`, `no_inverse_8_12`, `crt_example`.
* `totient_60`; `set_not_pairwise`: 6, 10, 15.
* `fermat_step`: F_n − 2 = (F_{n−1} − 2) F_{n−1}; `fermat_values`.
* `visible`: a lattice point t·(a, b) on the segment has integer t when a, b are coprime.
* `count_10`: exactly 63 of the 100 pairs up to 10 are coprime; `moebius_10`.
* `mersenne_step`; `tree_step`: the three branches of the tree keep Bézout's identity.
* `rsa_example`, `loops`.

Pure mathematics, so there is no experimental axiom. **Not proved here:** the limit 6/π² itself and the counts for N = 100 and N = 1000.
-/

namespace WikiPhysics.CoprimeIntegersBasics

theorem bezout_iff (a b : ℤ) : IsCoprime a b ↔ ∃ x y : ℤ, a * x + b * y = 1 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by linarith⟩
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by linarith⟩

theorem gcd_iff (a b : ℤ) : Int.gcd a b = 1 ↔ ∃ x y : ℤ, a * x + b * y = 1 := by
  rw [← bezout_iff, Int.isCoprime_iff_gcd_eq_one]

theorem bezout_35_22 : (8 : ℤ) * 22 - 5 * 35 = 1 ∧ Nat.gcd 35 22 = 1 := by decide

theorem jugs : (2 : ℤ) * 3 - 1 * 5 = 1 := by norm_num

theorem euclid_lemma (a b c x y : ℤ) (h : a * x + b * y = 1) (hd : a ∣ b * c) : a ∣ c := by
  obtain ⟨k, hk⟩ := hd
  exact ⟨c * x + k * y, by linear_combination (-c) * h + y * hk⟩

theorem euclid_lemma_needs_coprime : (6 : ℤ) ∣ 4 * 9 ∧ ¬ (6 : ℤ) ∣ 4 ∧ ¬ (6 : ℤ) ∣ 9 := by decide

theorem coprime_mul (a b c x y u v : ℤ) (h1 : a * x + b * y = 1) (h2 : a * u + c * v = 1) :
    ∃ s t : ℤ, a * s + b * c * t = 1 :=
  ⟨x * (a * u + c * v) + b * y * u, y * v, by linear_combination h2 * (a * x + b * y) + h1⟩

theorem mul_dvd (a b m x y : ℤ) (h : a * x + b * y = 1) (ha : a ∣ m) (hb : b ∣ m) : a * b ∣ m := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  exact ⟨l * x + k * y, by linear_combination (-m) * h + (a * x) * hl + (b * y) * hk⟩

theorem inverse_example : (8 * 22) % 35 = 1 ∧ (22 * 32) % 35 = 4 := by decide

theorem no_inverse_8_12 : (∀ x : ZMod 12, 8 * x ≠ 1) ∧ (8 : ZMod 12) * 2 = 8 * 5 ∧ (2 : ZMod 12) ≠ 5 := by decide

theorem crt_example : (3 : ℤ) * 5 - 2 * 7 = 1 ∧ 17 % 5 = 2 ∧ 17 % 7 = 3 := by decide

theorem totient_60 : Nat.totient 60 = 16 := by decide +kernel

theorem set_not_pairwise : Nat.gcd (Nat.gcd 6 10) 15 = 1 ∧ Nat.gcd 6 10 = 2 ∧ Nat.gcd 6 15 = 3 ∧ Nat.gcd 10 15 = 5 ∧
    (6 : ℤ) * 1 + 10 * 1 - 15 * 1 = 1 := by decide

theorem fermat_step (n : ℕ) : (2 : ℤ) ^ 2 ^ (n + 1) + 1 - 2 = ((2 : ℤ) ^ 2 ^ n + 1 - 2) * ((2 : ℤ) ^ 2 ^ n + 1) := by
  have e : (2 : ℤ) ^ 2 ^ (n + 1) = ((2 : ℤ) ^ 2 ^ n) ^ 2 := by
    rw [← pow_mul, pow_succ]
  rw [e]; ring

theorem fermat_values : (17 : ℤ) - 2 = 3 * 5 ∧ (257 : ℤ) - 2 = 3 * 5 * 17 ∧ (65537 : ℤ) - 2 = 3 * 5 * 17 * 257 := by norm_num

/-- if t a and t b are integers and a x + b y = 1 then t is an integer -/
theorem visible (t : ℝ) (a b x y p q : ℤ) (h : a * x + b * y = 1) (hp : t * a = p) (hq : t * b = q) :
    t = ((p * x + q * y : ℤ) : ℝ) := by
  have hr : (a : ℝ) * x + b * y = 1 := by exact_mod_cast h
  push_cast
  linear_combination (-t) * hr + (x : ℝ) * hp + (y : ℝ) * hq

theorem count_10 : ((Finset.range 10 ×ˢ Finset.range 10).filter (fun p => Nat.gcd (p.1 + 1) (p.2 + 1) = 1)).card = 63 := by
  decide +kernel

theorem moebius_10 : (100 : ℤ) - 25 - 9 - 4 + 1 - 1 + 1 = 63 := by norm_num

theorem mersenne_step (b r : ℕ) : (2 : ℤ) ^ (b + r) - 1 = 2 ^ r * (2 ^ b - 1) + (2 ^ r - 1) := by
  rw [pow_add]; ring

theorem tree_step (m n x y : ℤ) (h : m * x + n * y = 1) :
    (2 * m - n) * (-y) + m * (x + 2 * y) = 1 ∧ (2 * m + n) * y + m * (x - 2 * y) = 1 ∧ (m + 2 * n) * x + n * (y - 2 * x) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> linear_combination h

theorem rsa_example : (7 * 23) % 40 = 1 ∧ (5 - 1) * (11 - 1) = 40 := by decide

theorem loops : Nat.lcm 12 35 = 420 ∧ Nat.lcm 12 36 = 36 ∧ Nat.lcm 1000 1001 = 1001000 ∧ Nat.lcm 1000 1002 = 501000 := by decide +kernel

end WikiPhysics.CoprimeIntegersBasics
