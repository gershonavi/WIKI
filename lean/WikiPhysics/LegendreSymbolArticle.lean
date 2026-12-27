import Mathlib

/-!
# Legendre symbol — סימן לז'נדר

* `euler_criterion`, `multiplicative`, `reciprocity`, `minus_one`: the general theorems, from Mathlib.
* `residues_7`, `residues_13`: the lists of squares, by exhaustive search.
* `sym_12345`, `sym_45`: the two worked evaluations; `sym_5_23`: (5/23) = −1 and 5¹¹ ≡ −1 mod 23.
* `jacobi_warning`: J(2 | 15) = 1 although 2 is not a square modulo 15.
* `solovay_strassen`: J(5 | 561) = 1 but 5²⁸⁰ ≡ 67 mod 561, which shows that 561 is composite.
* `curve_points`: y² = x³ + x + 1 has 4 affine points modulo 7. `sqrt_two_23`: 18² ≡ 2 mod 23.
Not proved here: g² = (−1/p)p (Mathlib has it in general form), and the rule table for a = ±3, 5.
No experimental axiom: the article is pure mathematics.
-/

namespace WikiPhysics.LegendreSymbolArticle

open scoped NumberTheorySymbols

theorem euler_criterion (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2) := legendreSym.eq_pow p a

theorem multiplicative (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    legendreSym p (a * b) = legendreSym p a * legendreSym p b := legendreSym.mul p a b

theorem reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) :=
  legendreSym.quadratic_reciprocity hp hq hpq

theorem minus_one (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 :=
  ZMod.exists_sq_eq_neg_one_iff

theorem residues_7 : ∀ a : ZMod 7, a ≠ 0 → ((∃ x : ZMod 7, x * x = a) ↔ a = 1 ∨ a = 2 ∨ a = 4) := by
  decide

theorem residues_13 : ∀ a : ZMod 13, a ≠ 0 →
    ((∃ x : ZMod 13, x * x = a) ↔ a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 9 ∨ a = 10 ∨ a = 12) := by
  decide

theorem sym_12345 : J(12345 | 331) = -1 ∧ Nat.Prime 331 := by
  constructor <;> norm_num

theorem sym_45 : J(45 | 73) = -1 ∧ Nat.Prime 73 := by
  constructor <;> norm_num

theorem sym_5_23 : J(5 | 23) = -1 ∧ 5 ^ 11 % 23 = 22 := by
  constructor <;> norm_num

theorem jacobi_warning : J(2 | 15) = 1 ∧ ∀ x : ZMod 15, x * x ≠ 2 := by
  refine ⟨by norm_num, by decide⟩

theorem solovay_strassen : J(5 | 561) = 1 ∧ 5 ^ 280 % 561 = 67 := by
  refine ⟨by norm_num, ?_⟩
  have h : 5 ^ 140 % 561 = 463 := by norm_num
  have e : (5 : ℕ) ^ 280 = 5 ^ 140 * 5 ^ 140 := (pow_add 5 140 140)
  rw [e, Nat.mul_mod, h]

theorem curve_points :
    ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
      (fun q => q.2 * q.2 = q.1 * q.1 * q.1 + q.1 + 1)).card = 4 := by
  decide +kernel

theorem sqrt_two_23 : 2 ^ 6 % 23 = 18 ∧ 18 ^ 2 % 23 = 2 := by
  constructor <;> norm_num

end WikiPhysics.LegendreSymbolArticle
