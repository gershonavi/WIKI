import WikiPhysics.Basic

/-!
# Integer factorization — פירוק לגורמים

* No experimental axiom: the article is mathematical. The record table quotes published dates and efforts.
* `small_factor`: a composite n has a prime factor p with p² ≤ n (the bound of trial division).
* `difference_of_squares`: if n divides a·b but neither a nor b, then gcd(n, a) is a proper factor.
* `fermat_identity`: ab = ((a+b)/2)² − ((b−a)/2)².
* Worked examples: `trial`, `fermat`, `rho`, `p_minus_one`, `squares`, `rsa_toy`, `shor_15`, `shor_21`.
* History: `euler_F5`, `jevons`, `cole_M67`. `divisors_360`: 24 divisors, sum 1170, φ = 96.
* Not proved: running times, the heuristic L(n), complexity-class statements, the birthday estimate.
-/

namespace WikiPhysics.IntegerFactorizationArticle

theorem small_factor (n : ℕ) (h2 : 2 ≤ n) (hn : ¬ n.Prime) : ∃ p, p.Prime ∧ p ∣ n ∧ p ^ 2 ≤ n :=
  ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, Nat.minFac_sq_le_self (by omega) hn⟩

theorem difference_of_squares (n a b : ℕ) (hn : 0 < n) (h : n ∣ a * b) (ha : ¬ n ∣ a) (hb : ¬ n ∣ b) :
    1 < Nat.gcd n a ∧ Nat.gcd n a < n := by
  have hpos : 0 < Nat.gcd n a := Nat.gcd_pos_of_pos_left a hn
  have hne1 : Nat.gcd n a ≠ 1 := fun hg => hb (Nat.Coprime.dvd_of_dvd_mul_left hg h)
  have hnen : Nat.gcd n a ≠ n := by
    intro hg
    have hd := Nat.gcd_dvd_right n a
    rw [hg] at hd
    exact ha hd
  have hle : Nat.gcd n a ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left n a)
  constructor <;> omega

theorem fermat_identity (a b : ℚ) : a * b = ((a + b) / 2) ^ 2 - ((b - a) / 2) ^ 2 := by ring

theorem trial : 83 * 97 = 8051 ∧ Nat.Prime 83 ∧ Nat.Prime 97 ∧ 89 ^ 2 < 8051 ∧ 8051 < 90 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem fermat : 80 ^ 2 - 5959 = 21 ^ 2 ∧ 59 * 101 = 5959 := by constructor <;> norm_num

/-- the seven terms of the sequence and the gcd that reveals 97 -/
theorem rho : (2 ^ 2 + 1) % 8051 = 5 ∧ (5 ^ 2 + 1) % 8051 = 26 ∧ (26 ^ 2 + 1) % 8051 = 677 ∧
    (677 ^ 2 + 1) % 8051 = 7474 ∧ (7474 ^ 2 + 1) % 8051 = 2839 ∧ (2839 ^ 2 + 1) % 8051 = 871 ∧
    Nat.gcd (871 - 677) 8051 = 97 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem p_minus_one : 2 ^ 24 % 299 = 27 ∧ Nat.gcd (27 - 1) 299 = 13 ∧ 13 * 23 = 299 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem squares : 41 ^ 2 - 1649 = 32 ∧ 43 ^ 2 - 1649 = 200 ∧ 32 * 200 = 80 ^ 2 ∧ 41 * 43 % 1649 = 114 ∧
    Nat.gcd (114 - 80) 1649 = 17 ∧ 17 * 97 = 1649 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem rsa_toy : 4 ^ 3 % 33 = 31 ∧ 31 ^ 7 % 33 = 4 ∧ 3 * 7 % 20 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem shor_15 : 7 ^ 4 % 15 = 1 ∧ Nat.gcd (7 ^ 2 - 1) 15 = 3 ∧ Nat.gcd (7 ^ 2 + 1) 15 = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem shor_21 : 2 ^ 6 % 21 = 1 ∧ Nat.gcd (2 ^ 3 - 1) 21 = 7 ∧ Nat.gcd (2 ^ 3 + 1) 21 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem divisors_360 : (Nat.divisors 360).card = 24 ∧ (∑ d ∈ Nat.divisors 360, d) = 1170 ∧
    Nat.totient 360 = 96 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem euler_F5 : 2 ^ 32 + 1 = 641 * 6700417 := by norm_num

theorem jevons : 89681 * 96079 = 8616460799 := by norm_num

theorem cole_M67 : 2 ^ 67 - 1 = 193707721 * 761838257287 := by norm_num

end WikiPhysics.IntegerFactorizationArticle
