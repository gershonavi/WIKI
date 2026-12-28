import Mathlib

/-!
# Finite field — שדה סופי

* `card_prime_power`: a finite field has pⁿ elements; `exists_field`: for each pⁿ there is one; `unique_field`: any two of
  the same size are isomorphic (Mathlib's theorems, restated).
* `every_element_root`: a^q = a; `freshman`: (a+b)^p = a^p + b^p; `units_cyclic`: the multiplicative group is cyclic.
* `no_inverse_mod_six`: 2 has no inverse modulo 6.
* An explicit model of F₉ (pairs a + bi modulo 3): the eight powers of 1 + i are distinct from 0, reach every non-zero element, and
  Frobenius is conjugation.
* `clmul`, `aes_example`: the product 57·83 = C1 of the AES standard, computed with carry-less multiplication and reduction.
* `gf16_table`: the logarithm table of F₁₆; counts of irreducible polynomials, invertible matrices and points; Reed–Solomon example.

Pure mathematics, so no experimental axiom.
-/

namespace WikiPhysics.FiniteFieldMain

theorem card_prime_power (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p] :
    ∃ n : ℕ+, p.Prime ∧ Fintype.card F = p ^ (n : ℕ) := FiniteField.card F p

theorem exists_field (p n : ℕ) [Fact p.Prime] (h : n ≠ 0) : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n h

theorem unique_field (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] (h : Fintype.card F = Fintype.card K) :
    Nonempty (F ≃+* K) := by
  first
  | exact ⟨FiniteField.ringEquivOfCardEq F K h⟩
  | exact ⟨FiniteField.ringEquivOfCardEq h⟩

theorem every_element_root (F : Type) [Field F] [Fintype F] (a : F) : a ^ Fintype.card F = a := FiniteField.pow_card a

theorem freshman (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (a b : F) : (a + b) ^ p = a ^ p + b ^ p := by
  haveI : ExpChar F p := ExpChar.prime Fact.out
  have h := map_add (frobenius F p) a b
  simpa only [frobenius_def] using h

theorem units_cyclic (F : Type) [Field F] [Finite F] : IsCyclic Fˣ := inferInstance

theorem no_inverse_mod_six : ∀ x : ZMod 6, 2 * x ≠ 1 := by decide

theorem mod_seven : (3 : ZMod 7) * 1 + 5 = 1 ∧ (3 : ZMod 7) ^ 2 = 2 ∧ ∀ x : ZMod 7, x ^ 2 ≠ 3 := by decide

/-! ### Nine elements: a + b i with a, b modulo 3 -/

def mul9 (x y : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def pow9 (x : ZMod 3 × ZMod 3) : ℕ → ZMod 3 × ZMod 3
  | 0 => (1, 0)
  | n + 1 => mul9 (pow9 x n) x

theorem f9_examples : mul9 (1, 2) (2, 1) = (0, 2) ∧ mul9 (1, 1) (2, 1) = (1, 0) := by decide

theorem f9_primitive : pow9 (1, 1) 8 = (1, 0) ∧
    ∀ x : ZMod 3 × ZMod 3, x ≠ (0, 0) → ∃ k : Fin 8, pow9 (1, 1) k = x := by decide

theorem f9_frobenius : ∀ x : ZMod 3 × ZMod 3, pow9 x 3 = (x.1, -x.2) := by decide

/-! ### Binary fields: bit strings as polynomials over F₂ -/

/-- one step: if bit k of b is set add a; then a := a·x, reduced by f (degree n) -/
def clmul (n f : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
    (if b % 2 = 1 then a else 0) ^^^ clmul n f k (if 2 * a < 2 ^ n then 2 * a else (2 * a) ^^^ f) (b / 2)

theorem aes_example : clmul 8 0x11b 8 0x57 0x83 = 0xc1 := by decide

def pow16 : ℕ → ℕ
  | 0 => 1
  | k + 1 => clmul 4 0b10011 4 (pow16 k) 2

theorem gf16_table : (List.range 15).map pow16 = [1, 2, 4, 8, 3, 6, 12, 11, 5, 10, 7, 14, 15, 13, 9] ∧ pow16 15 = 1 := by decide

theorem gf16_product : clmul 4 0b10011 4 0b1011 0b0110 = 0b1111 ∧ clmul 4 0b10011 4 0b1101 0b1011 = 0b0110 := by decide

/-! ### Counting -/

theorem irreducible_counts :
    2 ^ 1 = 1 * 2 ∧ 2 ^ 2 = 1 * 2 + 2 * 1 ∧ 2 ^ 3 = 1 * 2 + 3 * 2 ∧ 2 ^ 4 = 1 * 2 + 2 * 1 + 4 * 3 ∧
    2 ^ 8 = 1 * 2 + 2 * 1 + 4 * 3 + 8 * 30 := by norm_num

theorem projective_plane_seven : 7 ^ 2 + 7 + 1 = 57 := by norm_num

/-- the invertible 2×2 matrices over F₂ -/
theorem gl2_f2 : (Finset.univ.filter (fun m : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) =>
    m.1.1 * m.2.2 - m.1.2 * m.2.1 ≠ 0)).card = 6 := by decide

/-- message (3, 2): the values of 3 + 2x at 0, 1, 2, 3, and the recovery from the last two -/
theorem reed_solomon_example :
    (3 + 2 * 0 : ZMod 7) = 3 ∧ (3 + 2 * 1 : ZMod 7) = 5 ∧ (3 + 2 * 2 : ZMod 7) = 0 ∧ (3 + 2 * 3 : ZMod 7) = 2 ∧
    ∀ a b : ZMod 7, a + b * 2 = 0 → a + b * 3 = 2 → a = 3 ∧ b = 2 := by decide

end WikiPhysics.FiniteFieldMain
