import Mathlib

/-!
# Cyclotomic polynomial — פולינום ציקלוטומי

* `factor_twelve`: x¹² − 1 is the product of Φ₁, Φ₂, Φ₃, Φ₄, Φ₆, Φ₁₂ written out.
* `phi_fifteen`, `phi_105`: the explicit polynomials satisfy the Möbius product formula (denominators cleared); Φ₁₀₅ has two coefficients −2.
* `product_formula`, `irreducible_over_Z`, `degree_totient`: the general theorems, quoted from Mathlib.
* `phi8_mod3`, `phi8_mod5`, `phi8_mod7`: x⁴ + 1 factors modulo 3, 5 and 7; `phi5_mod11`: Φ₅ has the four roots 3, 4, 5, 9 modulo 11.
* `value_factors`: 2¹² − 1 and Φ₅(10).

No experimental axiom: this is pure mathematics.
**Not checked:** the bound for two odd primes (proved in the text), the growth of coefficients, Wedderburn's theorem.
-/

namespace WikiPhysics.CyclotomicPolynomial

theorem factor_twelve (x : ℤ) :
    x ^ 12 - 1 = (x - 1) * (x + 1) * (x ^ 2 + x + 1) * (x ^ 2 + 1) * (x ^ 2 - x + 1) * (x ^ 4 - x ^ 2 + 1) := by ring

theorem phi_fifteen (x : ℤ) :
    (x ^ 15 - 1) * (x - 1) = (x ^ 8 - x ^ 7 + x ^ 5 - x ^ 4 + x ^ 3 - x + 1) * ((x ^ 3 - 1) * (x ^ 5 - 1)) := by ring

theorem phi_105 (x : ℤ) :
    (x ^ 105 - 1) * (x ^ 3 - 1) * (x ^ 5 - 1) * (x ^ 7 - 1) =
      (x ^ 48 + x ^ 47 + x ^ 46 - x ^ 43 - x ^ 42 - 2 * x ^ 41 - x ^ 40 - x ^ 39 + x ^ 36 + x ^ 35 + x ^ 34 + x ^ 33 + x ^ 32 + x ^ 31
        - x ^ 28 - x ^ 26 - x ^ 24 - x ^ 22 - x ^ 20 + x ^ 17 + x ^ 16 + x ^ 15 + x ^ 14 + x ^ 13 + x ^ 12 - x ^ 9 - x ^ 8 - 2 * x ^ 7
        - x ^ 6 - x ^ 5 + x ^ 2 + x + 1) * ((x ^ 35 - 1) * (x ^ 21 - 1) * (x ^ 15 - 1) * (x - 1)) := by ring

theorem product_formula (n : ℕ) (hn : 0 < n) :
    ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = Polynomial.X ^ n - 1 :=
  Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ

theorem irreducible_over_Z (n : ℕ) (hn : 0 < n) : Irreducible (Polynomial.cyclotomic n ℤ) :=
  Polynomial.cyclotomic.irreducible hn

theorem degree_totient (n : ℕ) : (Polynomial.cyclotomic n ℤ).natDegree = Nat.totient n :=
  Polynomial.natDegree_cyclotomic n ℤ

theorem phi8_mod3 : ∀ x : ZMod 3, x ^ 4 + 1 = (x ^ 2 + x - 1) * (x ^ 2 - x - 1) := by decide

theorem phi8_mod5 (x : ℤ) : (x ^ 2 + 2) * (x ^ 2 - 2) = x ^ 4 + 1 - 5 := by ring

theorem phi8_mod7 (x : ℤ) : (x ^ 2 + 3 * x + 1) * (x ^ 2 - 3 * x + 1) = x ^ 4 + 1 - 7 * x ^ 2 := by ring

theorem phi5_mod11 : ∀ x : ZMod 11, x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = 0 ↔ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9 := by decide

theorem value_factors : (2 : ℤ) ^ 12 - 1 = 1 * 3 * 7 * 5 * 3 * 13 ∧ (10 : ℤ) ^ 4 + 10 ^ 3 + 10 ^ 2 + 10 + 1 = 41 * 271 := by norm_num

end WikiPhysics.CyclotomicPolynomial
