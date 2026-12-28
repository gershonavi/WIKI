import Mathlib

/-!
# Galois group — חבורת גלואה

* `root_to_root`: an automorphism over K sends a root of f ∈ K[x] to a root of f. `order_eq_degree`: for a finite Galois extension
  the number of automorphisms is the degree (Mathlib).
* `discriminant_cubic`: for r + s + t = 0, ((r−s)(s−t)(t−r))² = −4p³ − 27q². `discriminant_values`: 81 and −108; `neg_108_not_square`.
* `cos_orbit`: if r is a root of x³ − 3x + 1, so is r² − 2.
* `mod_two`: x⁵ − x − 1 = (x² + x + 1)(x³ + x² + 1) over F₂; `mod_five_no_root`.
* `three_cycles`: the commutator of two 3-cycles with one common point is a 3-cycle; `S5_not_solvable` (Mathlib), so there is no formula for degree 5.
* `three_real_roots`: x⁵ − 6x + 3 changes sign three times.
* `cube_two_noncommuting`: the two automorphisms of the x³ − 2 example do not commute (as permutations of the roots).

Pure mathematics, so no experimental axiom. **Not proved here:** the fundamental theorem in the article's words, Dedekind's and Chebotarev's
theorems, the equivalence of solvability by radicals and solvability of the group. The prime counts of the article were computed numerically.
-/

namespace WikiPhysics.GaloisGroupMain

open Polynomial

theorem root_to_root (K L : Type) [Field K] [Field L] [Algebra K L] (f : K[X]) (s : L ≃ₐ[K] L) (a : L) (h : aeval a f = 0) :
    aeval (s a) f = 0 := by
  have h1 := Polynomial.aeval_algHom_apply (s : L →ₐ[K] L) a f
  rw [h, map_zero] at h1
  exact h1

theorem order_eq_degree (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    Nat.card (L ≃ₐ[K] L) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L

theorem discriminant_cubic (r s : ℚ) :
    let t := -r - s
    let p := r * s + s * t + t * r
    let q := -(r * s * t)
    ((r - s) * (s - t) * (t - r)) ^ 2 = -4 * p ^ 3 - 27 * q ^ 2 := by
  intro t p q
  simp only [t, p, q]
  ring

theorem discriminant_values : (-4 * (-3) ^ 3 - 27 * 1 ^ 2 : ℤ) = 9 ^ 2 ∧ (-4 * 0 ^ 3 - 27 * (-2) ^ 2 : ℤ) = -108 := by norm_num

theorem neg_108_not_square (x : ℚ) : x ^ 2 ≠ -108 := by
  intro h; nlinarith [sq_nonneg x]

theorem cos_orbit (r : ℝ) (h : r ^ 3 - 3 * r + 1 = 0) : (r ^ 2 - 2) ^ 3 - 3 * (r ^ 2 - 2) + 1 = 0 := by
  linear_combination (r ^ 3 - 3 * r - 1) * h

theorem mod_two : (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 1) = (X ^ 5 - X - 1 : (ZMod 2)[X]) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * h2

theorem mod_five_no_root : ∀ x : ZMod 5, x ^ 5 - x - 1 ≠ 0 := by decide

theorem mod_two_factors_no_root : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 ∧ x ^ 3 + x ^ 2 + 1 ≠ 0 := by decide

/-- g = (0 1 2), h = (2 3 4) as functions on five points -/
def g : Fin 5 → Fin 5 := ![1, 2, 0, 3, 4]
def g' : Fin 5 → Fin 5 := ![2, 0, 1, 3, 4]
def h : Fin 5 → Fin 5 := ![0, 1, 3, 4, 2]
def h' : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

theorem inverses : (∀ i, g (g' i) = i) ∧ ∀ i, h (h' i) = i := by decide

/-- g h g⁻¹ h⁻¹ moves exactly three points and its cube is the identity -/
theorem three_cycles : (Finset.univ.filter (fun i => g (h (g' (h' i))) ≠ i)).card = 3 ∧
    ∀ i, (fun j => g (h (g' (h' j)))) ((fun j => g (h (g' (h' j)))) ((fun j => g (h (g' (h' j)))) i)) = i := by decide

theorem S5_not_solvable : ¬ IsSolvable (Equiv.Perm (Fin 5)) := Equiv.Perm.fin_5_not_solvable

theorem three_real_roots : ((-2 : ℤ) ^ 5 - 6 * (-2) + 3 < 0) ∧ (0 < (0 : ℤ) ^ 5 - 6 * 0 + 3) ∧ ((1 : ℤ) ^ 5 - 6 * 1 + 3 < 0) ∧
    (0 < (2 : ℤ) ^ 5 - 6 * 2 + 3) := by norm_num

/-- roots of x³ − 2 numbered by the power of ω: ρ(k) = k + 1, κ(k) = −k -/
theorem cube_two_noncommuting : (-((0 : ZMod 3) + 1) = 2) ∧ (-(0 : ZMod 3) + 1 = 1) ∧ (2 : ZMod 3) ≠ 1 := by decide

theorem klein_group : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide

theorem chebotarev_shares : (1 / 6 : ℚ) + 3 / 6 + 2 / 6 = 1 ∧ 158 + 510 + 337 = 1005 := by norm_num

end WikiPhysics.GaloisGroupMain
