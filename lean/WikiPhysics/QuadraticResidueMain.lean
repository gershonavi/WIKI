import Mathlib

/-!
# Quadratic residue — שארית ריבועית

* `two_roots`: x² = y² modulo a prime forces x = ±y; `euler_criterion`, `minus_one`, `two_is_square`, `reciprocity`,
  `symbol_mul`: Mathlib's theorems, restated.
* `mod_eleven`, `mod_ten`, `mod_fifteen`: the sets of squares used in the article.
* `easy_root`: if a^{(p−1)/2} = 1 and p = 4k + 3 then (a^{k+1})² = a; `root_383`, `root_41`: the two worked roots.
* `lift_step`: the step of Hensel's lemma; `odd_square_mod_eight`.
* `pairs_17`, `pairs_19`: consecutive residues counted directly; `least_bound`: (m−1)n < p and m ≥ n give n(n−1) < p.
* `diffuser_7`: for d ≠ 0 the map l ↦ 2ld permutes ℤ/7, the reason why all diffraction orders are equally strong.
* `gm_example`: the Goldwasser–Micali example modulo 77.

Pure mathematics, so no experimental axiom. **Not proved here:** the general count of consecutive pairs, the Pólya–Vinogradov and Burgess bounds,
the excess of residues in the first half, the termination of the Tonelli–Shanks algorithm.
-/

namespace WikiPhysics.QuadraticResidueMain

theorem two_roots (p : ℕ) [Fact p.Prime] (x y : ZMod p) (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem euler_criterion (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) : IsSquare a ↔ a ^ (p / 2) = 1 := ZMod.euler_criterion p ha

theorem minus_one (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff

theorem two_is_square (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 :=
  ZMod.exists_sq_eq_two_iff hp

theorem reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) := legendreSym.quadratic_reciprocity hp hq hpq

theorem symbol_mul (p : ℕ) [Fact p.Prime] (a b : ℤ) : legendreSym p (a * b) = legendreSym p a * legendreSym p b :=
  legendreSym.mul p a b

theorem mod_eleven : (Finset.range 11).image (fun x => x ^ 2 % 11) = {0, 1, 3, 4, 5, 9} := by decide

theorem mod_ten : (Finset.range 10).image (fun x => x ^ 2 % 10) = {0, 1, 4, 5, 6, 9} := by decide

theorem mod_fifteen : (Finset.range 15).image (fun x => x ^ 2 % 15) = {0, 1, 4, 6, 9, 10} ∧
    (Finset.range 15).filter (fun x => x ^ 2 % 15 = 4) = {2, 7, 8, 13} ∧ Nat.gcd (7 - 2) 15 = 5 := by decide

theorem easy_root {R : Type*} [CommRing R] (a : R) (k : ℕ) (h : a ^ (2 * k + 1) = 1) : (a ^ (k + 1)) ^ 2 = a := by
  have e : (a ^ (k + 1)) ^ 2 = a ^ (2 * k + 1) * a := by ring
  rw [e, h, one_mul]

theorem root_383 : 169 ^ 2 % 383 = 219 ∧ 219 ^ 96 % 383 = 169 ∧ 383 = 4 * 95 + 3 := by norm_num

theorem root_41 : 28 ^ 2 % 41 = 5 ∧ 13 ^ 2 % 41 = 5 ∧ 3 ^ 20 % 41 = 40 ∧ 5 ^ 3 % 41 = 2 ∧ 5 ^ 5 % 41 = 9 := by norm_num

theorem five_mod_19 : 5 ^ 9 % 19 = 1 ∧ 9 ^ 2 % 19 = 5 := by norm_num

theorem lift_step (x a c p j : ℤ) (h : x ^ 2 = a + c * p) : (x + p * j) ^ 2 = a + p * (c + 2 * x * j) + p ^ 2 * j ^ 2 := by
  linear_combination h

theorem lift_example : (10 : ℤ) ^ 2 = 2 + 2 * 7 ^ 2 := by norm_num

theorem odd_square_mod_eight (k : ℤ) : ∃ m : ℤ, (2 * k + 1) ^ 2 = 8 * m + 1 := by
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by linear_combination 4 * hm⟩

theorem pairs_17 : (Finset.Icc 1 15).filter
    (fun k => (∃ x ∈ Finset.range 17, x ^ 2 % 17 = k) ∧ ∃ x ∈ Finset.range 17, x ^ 2 % 17 = k + 1) = {1, 8, 15} := by
  decide +kernel

theorem pairs_19 : (Finset.Icc 1 17).filter
    (fun k => (∃ x ∈ Finset.range 19, x ^ 2 % 19 = k) ∧ ∃ x ∈ Finset.range 19, x ^ 2 % 19 = k + 1) = {4, 5, 6, 16} := by
  decide +kernel

theorem least_bound (n m p : ℤ) (hn : 0 < n) (hm : n ≤ m) (h : (m - 1) * n < p) : n * (n - 1) < p := by nlinarith

theorem diffuser_7 : ∀ d : ZMod 7, d ≠ 0 → Function.Injective (fun l : ZMod 7 => 2 * l * d) := by decide

theorem gm_example : 6 * 5 ^ 2 % 77 = 73 ∧ 73 % 7 = 3 ∧ (∀ x ∈ Finset.range 7, x ^ 2 % 7 ≠ 3 ∧ x ^ 2 % 7 ≠ 6) ∧
    ∀ x ∈ Finset.range 11, x ^ 2 % 11 ≠ 6 := by decide

end WikiPhysics.QuadraticResidueMain
