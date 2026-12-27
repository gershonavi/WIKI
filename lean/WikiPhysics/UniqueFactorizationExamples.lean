import Mathlib

/-!
# Unique factorization domain — תחום פריקות יחידה

* `int_is_ufd`, `int_poly_is_ufd`: ℤ and ℤ[x] are unique factorization domains (instances of Mathlib).
* `prime_is_irreducible`, `irreducible_is_prime`: the two directions, the second in a UFD (Mathlib).
* `two_factorizations_neg5`, `two_factorizations_neg3`: 6 with w² = −5 and 4 with w² = −3, in any commutative ring.
* `no_norm_two`: a² + 5b² ≠ 2 for integers.
* `eisenstein_associates`: 1 + w = −2ω² when 2ω = −1 + w, w² = −3 (written without division).
* `gauss_division`: (7 + 4i) − 4(2 + i) = −1.
* `gcd_lcm`: gcd(360, 84) = 12 and lcm = 2520.
* `fermat_cube`: (a + bw)³ with w² = −2: the coefficients used in y² + 2 = x³; `fermat_solution`: 5² + 2 = 3³;
  `b_equation`: b(3a² − 2b²) = 1 has only the integer solutions b = 1, a = ±1.

No experimental axiom: this is pure mathematics.
-/

namespace WikiPhysics.UniqueFactorizationExamples

theorem int_is_ufd : UniqueFactorizationMonoid ℤ := inferInstance

theorem int_poly_is_ufd : UniqueFactorizationMonoid (Polynomial ℤ) := inferInstance

theorem prime_is_irreducible {R : Type*} [CommRing R] [IsDomain R] (p : R) (h : Prime p) :
    Irreducible p := h.irreducible

theorem irreducible_is_prime {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (p : R)
    (h : Irreducible p) : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp h

theorem two_factorizations_neg5 {R : Type*} [CommRing R] (w : R) (h : w ^ 2 = -5) :
    (1 + w) * (1 - w) = 6 ∧ (2 : R) * 3 = 6 := by
  constructor
  · linear_combination -h
  · norm_num

theorem two_factorizations_neg3 {R : Type*} [CommRing R] (w : R) (h : w ^ 2 = -3) :
    (1 + w) * (1 - w) = 4 ∧ (2 : R) * 2 = 4 := by
  constructor
  · linear_combination -h
  · norm_num

theorem no_norm_two (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 2 := by
  intro h
  have hb : b = 0 := by
    by_contra hb
    have h1 : 1 ≤ b ^ 2 := by
      have h3 := sq_nonneg b
      have h2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      omega
    nlinarith [sq_nonneg a]
  subst hb
  have h1 : a < 2 := by nlinarith
  have h2 : -2 < a := by nlinarith
  interval_cases a <;> norm_num at h

theorem eisenstein_associates (w t : ℂ) (h : w ^ 2 = -3) (ht : 2 * t = -1 + w) :
    2 * (1 + w) = -((2 * t) ^ 2) := by
  rw [ht]
  linear_combination h

theorem gauss_division : (7 + 4 * Complex.I) - 4 * (2 + Complex.I) = -1 := by ring

theorem gcd_lcm : Nat.gcd 360 84 = 12 ∧ Nat.lcm 360 84 = 2520 := by
  first | decide | norm_num

theorem fermat_cube {R : Type*} [CommRing R] (a b w : R) (h : w ^ 2 = -2) :
    (a + b * w) ^ 3 = (a ^ 3 - 6 * a * b ^ 2) + (3 * a ^ 2 * b - 2 * b ^ 3) * w := by
  linear_combination (3 * a * b ^ 2 + b ^ 3 * w) * h

theorem fermat_solution : (5 : ℤ) ^ 2 + 2 = 3 ^ 3 := by norm_num

theorem b_equation (a b : ℤ) (h : b * (3 * a ^ 2 - 2 * b ^ 2) = 1) : b = 1 ∧ (a = 1 ∨ a = -1) := by
  have hu : b = 1 ∨ b = -1 := by
    first
      | exact Int.eq_one_or_neg_one_of_mul_eq_one h
      | exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h)
      | exact Int.isUnit_iff.mp (isUnit_of_mul_eq_one _ _ h)
  rcases hu with hb | hb
  · subst hb
    refine ⟨rfl, ?_⟩
    have h1 : (a - 1) * (a + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left; linarith
    · right; linarith
  · subst hb
    exfalso
    have h1 : 3 * a ^ 2 = 1 := by nlinarith
    omega

end WikiPhysics.UniqueFactorizationExamples
