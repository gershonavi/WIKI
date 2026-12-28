import Mathlib

/-!
# Vector space — מרחב וקטורי

* `zero_times`, `neg_one_times`: 0·v = 0 and (−1)·v = −v, derived from the axioms as in the article.
* `dependent_example`, `coordinates_unique`: worked examples; `not_closed`: the line y = x + 1.
* `fib_space_closed`: the sequences with s(n+2) = s(n+1) + s(n) are closed under linear combinations;
  `geometric_solution`, `binet`: (φⁿ − ψⁿ)/√5 is the Fibonacci sequence, by induction.
* `magic_square`: all eight sums of the parametrized 3×3 square are 3c, and `magic_centre`.
* `rank_nullity`: from Mathlib; `nontrivial_solution`: a linear map from dimension 5 to dimension 3 has a nonzero kernel element.
* `derivative_nilpotent`: the derivative matrix satisfies D³ = 0; `hamming`: 16·(1 + 7) = 2⁷; `count_vectors`.

Pure mathematics, so there is no experimental axiom. **Not proved here:** the existence of a basis in every vector space and that the parametrized squares
are all the magic squares.
-/

namespace WikiPhysics.VectorSpaceBasics

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem zero_times (v : V) : (0 : F) • v = 0 := by
  have h : (0 : F) • v + (0 : F) • v = (0 : F) • v := by rw [← add_smul, add_zero]
  exact add_eq_left.mp h

theorem neg_one_times (v : V) : (-1 : F) • v = -v := by
  apply eq_neg_of_add_eq_zero_right
  calc v + (-1 : F) • v = (1 : F) • v + (-1 : F) • v := by rw [one_smul]
    _ = ((1 : F) + (-1)) • v := by rw [add_smul]
    _ = 0 := by rw [add_neg_cancel, zero_smul]

theorem dependent_example : (1 * 1 - 2 * 4 + 1 * 7 : ℤ) = 0 ∧ (1 * 2 - 2 * 5 + 1 * 8 : ℤ) = 0 ∧ (1 * 3 - 2 * 6 + 1 * 9 : ℤ) = 0 := by norm_num

theorem coordinates_unique (x y : ℝ) : (x + 2 * y = 4 ∧ x + y = 3) ↔ (x = 2 ∧ y = 1) := by
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; subst h1; subst h2; norm_num

/-- the sum of two points of the line y = x + 1 is never on the line -/
theorem not_closed (x1 y1 x2 y2 : ℝ) (h1 : y1 = x1 + 1) (h2 : y2 = x2 + 1) : y1 + y2 ≠ (x1 + x2) + 1 := by
  intro h; linarith

theorem fib_space_closed (s t : ℕ → ℝ) (a b : ℝ) (hs : ∀ n, s (n + 2) = s (n + 1) + s n) (ht : ∀ n, t (n + 2) = t (n + 1) + t n) (n : ℕ) :
    a * s (n + 2) + b * t (n + 2) = (a * s (n + 1) + b * t (n + 1)) + (a * s n + b * t n) := by
  rw [hs, ht]; ring

theorem geometric_solution (r : ℝ) (h : r ^ 2 = r + 1) (n : ℕ) : r ^ (n + 2) = r ^ (n + 1) + r ^ n := by
  rw [pow_add, h]; ring

theorem binet_pair (p q : ℝ) (hp : p ^ 2 = p + 1) (hq : q ^ 2 = q + 1) (n : ℕ) :
    p ^ n - q ^ n = (p - q) * (Nat.fib n : ℝ) ∧ p ^ (n + 1) - q ^ (n + 1) = (p - q) * (Nat.fib (n + 1) : ℝ) := by
  induction n with
  | zero => constructor <;> simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have e : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [e, Nat.cast_add]
    have g1 := geometric_solution p hp k
    have g2 := geometric_solution q hq k
    have e1 : p ^ (k + 1 + 1) = p ^ (k + 1) + p ^ k := g1
    have e2 : q ^ (k + 1 + 1) = q ^ (k + 1) + q ^ k := g2
    rw [e1, e2]
    linear_combination h1 + h2

theorem golden_roots (s : ℝ) (h : s ^ 2 = 5) : ((1 + s) / 2) ^ 2 = (1 + s) / 2 + 1 ∧ ((1 - s) / 2) ^ 2 = (1 - s) / 2 + 1 := by
  constructor <;> linear_combination (1 / 4) * h

theorem binet (n : ℕ) : (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5 = Nat.fib n := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 5 ≠ 0 := by positivity
  obtain ⟨hp, hq⟩ := golden_roots (Real.sqrt 5) h5
  rw [(binet_pair _ _ hp hq n).1, div_eq_iff h0]
  ring

theorem magic_square (a b c : ℤ) :
    (c + a) + (c - a - b) + (c + b) = 3 * c ∧ (c - a + b) + c + (c + a - b) = 3 * c ∧ (c - b) + (c + a + b) + (c - a) = 3 * c ∧
      (c + a) + (c - a + b) + (c - b) = 3 * c ∧ (c - a - b) + c + (c + a + b) = 3 * c ∧ (c + b) + (c + a - b) + (c - a) = 3 * c ∧
      (c + a) + c + (c - a) = 3 * c ∧ (c + b) + c + (c - b) = 3 * c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem magic_centre (S c : ℚ) (h : 4 * S = 3 * S + 3 * c) : S = 3 * c := by linarith

theorem rank_nullity [FiniteDimensional F V] (T : V →ₗ[F] W) :
    Module.finrank F (LinearMap.range T) + Module.finrank F (LinearMap.ker T) = Module.finrank F V := LinearMap.finrank_range_add_finrank_ker T

theorem nontrivial_solution (T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) : 2 ≤ Module.finrank ℝ (LinearMap.ker T) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (Fin 3 → ℝ) := Submodule.finrank_le _
  rw [Module.finrank_fin_fun] at h1 h2
  omega

theorem derivative_nilpotent : (!![0, 1, 0; 0, 0, 2; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℤ) ^ 3 = 0 := by
  first
    | decide
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three])

theorem hamming : 2 ^ 4 * (1 + 7) = 2 ^ 7 := by norm_num

theorem count_vectors (q n : ℕ) [NeZero q] : Fintype.card (Fin n → ZMod q) = q ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

end WikiPhysics.VectorSpaceBasics
