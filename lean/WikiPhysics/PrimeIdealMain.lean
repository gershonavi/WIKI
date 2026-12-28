import Mathlib

/-!
# Prime ideal — אידיאל ראשוני

General facts (Mathlib): `quotient_domain`, `maximal_prime`, `comap_prime`, `exists_maximal`, `nilradical_eq`,
`finite_domain_field`.
* `integers`: (p) is prime in ℤ for a prime p; `six_not_prime`: 4·9 ∈ (6) with neither factor in it.
* `p_squared`, `q_qbar`, `p_q`: the generator identities behind 𝔭² = (2), 𝔮𝔮̄ = (3), 𝔭𝔮 = (1+√−5), with t² = −5.
* `residue_map`: a + bθ ↦ a − b is compatible with multiplication modulo 2 because (−1)² = −5 mod 2.
* `split_five`, `inert_seven`, `ramified_two`: x² + 1 modulo 5, 7 and 2; `gauss_mod_five`: a + 3b modulo 5 respects products.
* `nil_mod_twelve`: in ℤ/12 the elements 0 and 6 are exactly the nilpotent ones.

Pure mathematics, so no experimental axiom. **Not proved here:** unique factorisation of ideals in number fields (in Mathlib, only quoted),
the Nullstellensatz, the statements on schemes and on matrix rings.
-/

namespace WikiPhysics.PrimeIdealMain

theorem quotient_domain {R : Type*} [CommRing R] (P : Ideal R) : IsDomain (R ⧸ P) ↔ P.IsPrime := Ideal.Quotient.isDomain_iff_prime P

theorem maximal_prime {R : Type*} [CommRing R] (M : Ideal R) (h : M.IsMaximal) : M.IsPrime := h.isPrime

theorem comap_prime {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : Ideal S) (h : P.IsPrime) : (P.comap f).IsPrime :=
  Ideal.comap_isPrime f P

theorem exists_maximal (R : Type*) [CommRing R] [Nontrivial R] : ∃ M : Ideal R, M.IsMaximal := Ideal.exists_maximal R

theorem nilradical_eq (R : Type*) [CommRing R] : nilradical R = sInf {J : Ideal R | J.IsPrime} := nilradical_eq_sInf R

theorem integers (p : ℕ) (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime := by
  rw [Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)]
  exact Nat.prime_iff_prime_int.mp hp

theorem six_not_prime : (6 : ℤ) ∣ 4 * 9 ∧ ¬ (6 : ℤ) ∣ 4 ∧ ¬ (6 : ℤ) ∣ 9 := by decide

section sqrt_minus_five
variable {R : Type*} [CommRing R] (t : R) (ht : t ^ 2 = -5)
include ht

/-- the generators 4, 2+2t, (1+t)² of 𝔭² are multiples of 2, and 2 is a combination of them -/
theorem p_squared : (1 + t) ^ 2 = 2 * (-2 + t) ∧ (2 + 2 * t) - (1 + t) ^ 2 - 4 = 2 := by
  constructor
  · linear_combination ht
  · linear_combination -ht

theorem q_qbar : (1 + t) * (1 - t) = 3 * 2 ∧ (9 : R) - (1 + t) * (1 - t) = 3 := by
  constructor
  · linear_combination -ht
  · linear_combination ht

/-- the generators 6, (1+t)² of 𝔭𝔮 are multiples of 1+t, and 1+t = (3+3t) − (2+2t) -/
theorem p_q : (6 : R) = (1 + t) * (1 - t) ∧ (1 + t) = (3 + 3 * t) - (2 + 2 * t) := by
  constructor
  · linear_combination ht
  · ring

end sqrt_minus_five

theorem residue_map : ∀ a b x y : ZMod 2, (a - b) * (x - y) = (a * x - 5 * (b * y)) - (a * y + b * x) := by decide

theorem split_five : ∀ x : ZMod 5, x ^ 2 + 1 = (x - 2) * (x - 3) := by decide

theorem inert_seven : ∀ x : ZMod 7, x ^ 2 + 1 ≠ 0 := by decide

theorem ramified_two : ∀ x : ZMod 2, x ^ 2 + 1 = (x + 1) ^ 2 := by decide

theorem gauss_mod_five : ∀ a b x y : ZMod 5, (a + 3 * b) * (x + 3 * y) = (a * x - b * y) + 3 * (a * y + b * x) := by decide +kernel

theorem gauss_example : (2 + Complex.I) * (1 + Complex.I) = 1 + 3 * Complex.I := by linear_combination Complex.I_sq

theorem nil_mod_twelve : ∀ a : ZMod 12, (a = 0 ∨ a = 6) ↔ a ^ 2 = 0 := by decide

theorem finite_domain_field (R : Type*) [CommRing R] [IsDomain R] [Finite R] : IsField R := Finite.isField_of_domain R

theorem matrix_square : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = 0 := by decide

end WikiPhysics.PrimeIdealMain
