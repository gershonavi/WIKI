import Mathlib

/-!
# Algebraic closure — סגור אלגברי

* `exists_closure`: every field has an algebraically closed algebraic extension (Mathlib's construction); `unique_closure`: two of them are isomorphic over K.
* `complex_closed`: ℂ is algebraically closed; `sqrt_complex`: the formula for u, v squares to a + b i (given 2uv = b); `sqrt_example`.
* `sum_of_roots_algebraic`: √2 + √3 is a root of x⁴ − 10x² + 1.
* `finite_not_closed`: x^q − x + 1 has no root in a field with q elements.
* `no_root_F2`, `omega_cubed`, `omega_second_root`: the field with four elements.
* `one_root`: x^p − s^p = (x − s)^p in characteristic p.

Pure mathematics; no experimental axiom. **Not checked:** countability, the Puiseux and Artin–Schreier theorems, ℂ_p.
-/

namespace WikiPhysics.AlgClosureBasics

noncomputable section

theorem exists_closure (K : Type) [Field K] : ∃ (L : Type) (_ : Field L) (_ : Algebra K L), IsAlgClosed L ∧ Algebra.IsAlgebraic K L :=
  ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem unique_closure (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [IsAlgClosure K L] [IsAlgClosure K M] :
    Nonempty (L ≃ₐ[K] M) := ⟨IsAlgClosure.equiv K L M⟩

theorem complex_closed : IsAlgClosed ℂ := inferInstance

theorem sqrt_complex (a b u v : ℝ) (h1 : u ^ 2 - v ^ 2 = a) (h2 : 2 * u * v = b) :
    ((u : ℂ) + v * Complex.I) ^ 2 = a + b * Complex.I := by
  have h3 : ((u : ℂ) + v * Complex.I) ^ 2 = ((u ^ 2 - v ^ 2 : ℝ) : ℂ) + ((2 * u * v : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (v : ℂ) ^ 2 * Complex.I_sq
  rw [h3, h1, h2]

theorem sqrt_example : ((2 : ℂ) + Complex.I) ^ 2 = 3 + 4 * Complex.I := by
  linear_combination Complex.I_sq

theorem sum_of_roots_algebraic (a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) : (a + b) ^ 4 - 10 * (a + b) ^ 2 + 1 = 0 := by
  have h : (a * b) ^ 2 = 6 := by rw [mul_pow, ha, hb]; norm_num
  have h1 : (a + b) ^ 2 = 5 + 2 * (a * b) := by linear_combination ha + hb
  have h2 : (a + b) ^ 4 = (5 + 2 * (a * b)) ^ 2 := by rw [← h1]; ring
  rw [h2, h1]
  linear_combination 4 * h

theorem finite_not_closed {K : Type*} [Field K] [Fintype K] (a : K) : a ^ Fintype.card K - a + 1 ≠ 0 := by
  rw [FiniteField.pow_card]; simp

theorem no_root_F2 : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide

theorem omega_cubed {F : Type*} [Field F] (w : F) (h : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * h

theorem omega_second_root {F : Type*} [Field F] [CharP F 2] (w : F) (h : w ^ 2 + w + 1 = 0) :
    (w + 1) ^ 2 + (w + 1) + 1 = 0 ∧ w * (w + 1) = 1 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  constructor
  · linear_combination h + (w + 1) * h2
  · linear_combination h - h2

theorem one_root {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (x s : F) : x ^ p - s ^ p = (x - s) ^ p := by
  first | exact (sub_pow_char x s).symm | exact (sub_pow_char x s p).symm | exact (sub_pow_char p x s).symm

end

end WikiPhysics.AlgClosureBasics
