import Mathlib

/-!
# Boolean algebra — אלגברה בוליאנית

* Two-valued algebra, checked on all rows: `de_morgan`, `majority_simplified`, `nand_universal`, `full_adder`
  (sum + 2·carry = a + b + c), `ring_form` (x ∨ y = x ⊕ y ⊕ xy), `modus_ponens`.
* Abstract algebra, in any `BooleanAlgebra`: `idempotent_from_axioms`, `absorption_from_axioms` follow the
  chain of the article; `order_iff`: x ≤ y iff x ⊓ y = x; `atom_dichotomy`: an atom lies below x or below xᶜ.
* `count_functions`: there are 2^(2^n) Boolean functions of n variables.
* `divisors_30`, `divisors_12`: every divisor of 30 has the complement 30/d, while 2 has none among those of 12.
* `two_dice`: 1 − (5/6)² = 11/36.
Not proved here: that every finite Boolean algebra is a power set, and Stone's theorem.
No experimental axiom: the article is pure mathematics.
-/

namespace WikiPhysics.BooleanAlgebraArticle

theorem de_morgan : ∀ x y : Bool, (!(x && y)) = (!x || !y) ∧ (!(x || y)) = (!x && !y) := by decide

theorem majority_simplified : ∀ x y z : Bool,
    ((!x && y && z) || (x && !y && z) || (x && y && !z) || (x && y && z))
      = ((y && z) || (x && z) || (x && y)) := by decide

def nand (x y : Bool) : Bool := !(x && y)

theorem nand_universal : ∀ x y : Bool, nand x x = !x ∧
    nand (nand x y) (nand x y) = (x && y) ∧ nand (nand x x) (nand y y) = (x || y) := by decide

theorem full_adder : ∀ a b c : Bool,
    (xor (xor a b) c).toNat + 2 * ((a && b) || (c && xor a b)).toNat = a.toNat + b.toNat + c.toNat := by
  decide

theorem carry_is_majority : ∀ a b c : Bool,
    ((a && b) || (c && xor a b)) = ((b && c) || (a && c) || (a && b)) := by decide

theorem ring_form : ∀ x y : Bool, (x || y) = xor (xor x y) (x && y) := by decide

theorem modus_ponens : ∀ x y : Bool, (!((!x || y) && x) || y) = true := by decide

section Abstract

variable {α : Type*} [BooleanAlgebra α]

theorem idempotent_from_axioms (x : α) : x ⊔ x = x := by
  calc x ⊔ x = (x ⊔ x) ⊓ ⊤ := by rw [inf_top_eq]
    _ = (x ⊔ x) ⊓ (x ⊔ xᶜ) := by rw [sup_compl_eq_top]
    _ = x ⊔ x ⊓ xᶜ := by rw [← sup_inf_left]
    _ = x ⊔ ⊥ := by rw [inf_compl_eq_bot]
    _ = x := by rw [sup_bot_eq]

theorem absorption_from_axioms (x y : α) : x ⊔ x ⊓ y = x := by
  calc x ⊔ x ⊓ y = x ⊓ ⊤ ⊔ x ⊓ y := by rw [inf_top_eq]
    _ = x ⊓ (⊤ ⊔ y) := by rw [← inf_sup_left]
    _ = x ⊓ ⊤ := by rw [top_sup_eq]
    _ = x := by rw [inf_top_eq]

theorem de_morgan_abstract (x y : α) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ ∧ (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ :=
  ⟨compl_inf, compl_sup⟩

theorem order_iff (x y : α) : x ≤ y ↔ x ⊓ y = x := inf_eq_left.symm

theorem atom_dichotomy (p x : α) (hp : IsAtom p) : p ≤ x ∨ p ≤ xᶜ := by
  rcases hp.le_iff.mp (inf_le_left : p ⊓ x ≤ p) with h | h
  · right
    exact (disjoint_iff.mpr h).le_compl_right
  · left
    exact inf_eq_left.mp h

end Abstract

theorem count_functions (n : ℕ) : Fintype.card ((Fin n → Bool) → Bool) = 2 ^ 2 ^ n := by
  simp

theorem divisors_30 : ∀ d ∈ Nat.divisors 30, Nat.gcd d (30 / d) = 1 ∧ Nat.lcm d (30 / d) = 30 := by
  decide +kernel

theorem divisors_12 : ∀ d ∈ Nat.divisors 12, ¬ (Nat.gcd 2 d = 1 ∧ Nat.lcm 2 d = 12) := by
  decide +kernel

theorem two_dice : (1 : ℚ) - (5 / 6) ^ 2 = 11 / 36 := by norm_num

end WikiPhysics.BooleanAlgebraArticle
