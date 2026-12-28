import Mathlib

/-!
# Twin prime — ראשוניים תאומים

* `six_divides`: if p > 3 and p, p + 2 are prime, then 6 ∣ p + 1. `triplet`: p, p + 2, p + 4 all prime only for p = 3.
* `sum_twelve`: 12 divides the sum of such a pair.
* `below_hundred`: exactly 8 pairs below 100; `sieve_210`: 15 residues mod 210 survive.
* `clement_mod_right`: the congruence step of Clement's theorem; `clement_five`, `clement_seven`.
* `constant_factors`: the first factors of C₂. `cousins_sexy`: 8 pairs at distance 4 and 15 at distance 6 below 100.
* `not_admissible`, `admissible`: {0,2,4} covers all residues mod 3 and {0,2,6} does not. `prediction_error`.

Pure mathematics, so no experimental axiom. **Not proved here:** Brun's theorem, Chen's theorem, bounded gaps; the counts above 100 were computed outside Lean.
-/

namespace WikiPhysics.TwinPrimeMain

theorem not_dvd_of_prime (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (h : q < p) : ¬ q ∣ p := fun hd => by
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  omega

theorem six_divides (p : ℕ) (h3 : 3 < p) (h1 : p.Prime) (h2 : (p + 2).Prime) : 6 ∣ p + 1 := by
  have a := not_dvd_of_prime 2 p Nat.prime_two h1 (by omega)
  have b := not_dvd_of_prime 3 p Nat.prime_three h1 (by omega)
  have c := not_dvd_of_prime 3 (p + 2) Nat.prime_three h2 (by omega)
  have e : p % 2 = 1 := by omega
  have r : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases r with r | r | r
  · exact absurd (Nat.dvd_of_mod_eq_zero r) b
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega : (p + 2) % 3 = 0)) c
  · omega

theorem sum_twelve (p : ℕ) (h3 : 3 < p) (h1 : p.Prime) (h2 : (p + 2).Prime) : 12 ∣ p + (p + 2) := by
  have := six_divides p h3 h1 h2
  omega

theorem triplet (p : ℕ) (h1 : p.Prime) (h2 : (p + 2).Prime) (h3 : (p + 4).Prime) : p = 3 := by
  by_contra hne
  have h2' := h1.two_le
  rcases Nat.lt_or_ge 3 p with h | h
  · have b := not_dvd_of_prime 3 p Nat.prime_three h1 h
    have c := not_dvd_of_prime 3 (p + 2) Nat.prime_three h2 (by omega)
    have d := not_dvd_of_prime 3 (p + 4) Nat.prime_three h3 (by omega)
    have r : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases r with r | r | r
    · exact absurd (Nat.dvd_of_mod_eq_zero r) b
    · exact absurd (Nat.dvd_of_mod_eq_zero (by omega : (p + 2) % 3 = 0)) c
    · exact absurd (Nat.dvd_of_mod_eq_zero (by omega : (p + 4) % 3 = 0)) d
  · have : p = 2 := by omega
    subst this
    exact absurd h2 (by norm_num)

theorem below_hundred : (Finset.range 99).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)) = {3, 5, 11, 17, 29, 41, 59, 71} := by decide +kernel

theorem cousins_sexy : ((Finset.range 97).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 4))).card = 8 ∧
    ((Finset.range 95).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 6))).card = 15 := by decide +kernel

theorem sieve_210 : (Finset.range 210).filter (fun n => Nat.gcd (n * (n + 2)) 210 = 1) =
    {11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 167, 179, 191, 197, 209} := by decide +kernel

/-- with F = (n−1)!: the expression of Clement and 4F + 2 agree modulo n + 2 -/
theorem clement_mod_right (n F : ℤ) : 4 * (F + 1) + n ≡ 4 * F + 2 [ZMOD n + 2] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  exact ⟨1, by ring⟩

/-- (n+1) n ≡ 2 modulo n + 2 -/
theorem clement_factorial (n : ℤ) : (n + 1) * n ≡ 2 [ZMOD n + 2] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  exact ⟨n - 1, by ring⟩

theorem clement_five : 4 * (Nat.factorial 4 + 1) + 5 = 3 * (5 * 7) := by decide

theorem clement_seven : 4 * (Nat.factorial 6 + 1) + 7 = 45 * (7 * 9) + 56 := by decide

theorem constant_factors : (3 * 1 / 2 ^ 2 : ℚ) = 3 / 4 ∧ (5 * 3 / 4 ^ 2 : ℚ) = 15 / 16 ∧ (7 * 5 / 6 ^ 2 : ℚ) = 35 / 36 ∧
    (3 / 4 * (15 / 16) * (35 / 36) : ℚ) = 175 / 256 := by norm_num

theorem local_factor (p : ℚ) (h0 : p ≠ 0) (h1 : p - 1 ≠ 0) : (1 - 2 / p) / (1 - 1 / p) ^ 2 = p * (p - 2) / (p - 1) ^ 2 := by
  have h2 : 1 - 1 / p = (p - 1) / p := by field_simp
  have h3 : 1 - 2 / p = (p - 2) / p := by field_simp
  rw [h2, h3]
  field_simp

theorem not_admissible : ({0 % 3, 2 % 3, 4 % 3} : Finset ℕ) = {0, 1, 2} := by decide

theorem admissible : ({0 % 3, 2 % 3, 6 % 3} : Finset ℕ) = {0, 2} := by decide

theorem prediction_error : (808675901493606 - 808675888577436 : ℚ) / 808675888577436 < 1 / 60000000 := by norm_num

theorem near_a_million : (686 : ℚ) < 1.3203236 * 100000 / 13.8643 ^ 2 ∧ (1.3203236 * 100000 / 13.8643 ^ 2 : ℚ) < 688 := by norm_num

theorem brun_tail : |(1.7108 : ℚ) + 2.6406 / 13.816 - 1.9019| < 0.0002 := by norm_num [abs_lt]

end WikiPhysics.TwinPrimeMain
