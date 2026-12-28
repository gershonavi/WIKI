import Mathlib

/-!
# Number theory course, lessons 24, 24a, 24b, 24c: the unit distance problem

This file checks the identities, the examples and the small deductions of the lessons. No axioms are added.
It does NOT check the theorem itself (the disproof of Erdős's unit distance conjecture): the lattice counting,
the class group argument and the class field theory input are proved or cited in the text of the lessons, not here.
What is proved here in full generality: the algebra of the two upper bounds, the statement that in a CM field
"absolute value 1" does not depend on the embedding, the parameter condition `k + 1 > 18 r^3 / π`, and the
last step of the Golod-Shafarevich argument for 5 generators and 6 relations.
-/

namespace UnitDistanceLessons

/-! ## Lesson 24: the grid and the upper bounds -/

theorem sums_of_two_squares : 1 ^ 2 + 8 ^ 2 = 65 ∧ 4 ^ 2 + 7 ^ 2 = 65 ∧
    1 ^ 2 + 18 ^ 2 = 325 ∧ 6 ^ 2 + 17 ^ 2 = 325 ∧ 10 ^ 2 + 15 ^ 2 = 325 := by norm_num

/-- pairs at distance 5 in the 10 x 10 grid -/
theorem grid_10_distance_5 : 2 * 10 * (10 - 5) + 4 * (10 - 3) * (10 - 4) = 268 := by norm_num

/-- pairs at distance sqrt 65 in the 20 x 20 grid -/
theorem grid_20_distance_65 : 4 * (20 - 1) * (20 - 8) + 4 * (20 - 4) * (20 - 7) = 1744 := by norm_num

/-- the product of two sums of two squares (multiplicativity of the norm of Z[i]) -/
theorem norm_mul (a b c d : ℤ) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by ring

/-- the algebra behind `E ≤ n/4 (1 + sqrt (8n - 7))` -/
theorem cherry_bound (E n : ℝ) (h : 2 * E ^ 2 - n * E - n ^ 2 * (n - 1) ≤ 0) :
    (4 * E - n) ^ 2 ≤ n ^ 2 * (8 * n - 7) := by nlinarith

/-- hexagon with its centre: number of cherries -/
theorem hexagon_cherries : Nat.choose 6 2 + 6 * Nat.choose 3 2 = 33 ∧ 2 * Nat.choose 7 2 = 42 := by
  decide

/-- the choice p = 4V/E in the crossing lemma -/
theorem crossing_choice (E V : ℝ) (hE : E ≠ 0) (hV : V ≠ 0) :
    E / (4 * V / E) ^ 2 - 3 * V / (4 * V / E) ^ 3 = E ^ 3 / (64 * V ^ 2) := by
  field_simp
  ring

/-- the last step of the bound: E^3 / (64 n^2) < n^2 gives E^3 < (4 n^(4/3))^3 = 64 n^4 -/
theorem szekely_last_step (E n : ℝ) (hn : 0 < n) (h : E ^ 3 / (64 * n ^ 2) < n ^ 2) :
    E ^ 3 < 64 * n ^ 4 := by
  rw [div_lt_iff₀ (by positivity)] at h
  nlinarith

/-- translating by a new unit vector: the recursion of exercise 3 -/
theorem cube_recursion (k : ℕ) : 2 * (k * 2 ^ k) + 2 * 2 ^ k = (k + 1) * 2 ^ (k + 1) := by ring

/-! ## Lesson 24a: CM fields, window -/

/-- In a field with an operation that every embedding turns into complex conjugation (a CM field),
absolute value 1 in one embedding means absolute value 1 in every embedding. -/
theorem cm_abs_one {K : Type*} [Field K] (c : K → K)
    (h : ∀ (σ : K →+* ℂ) (x : K), σ (c x) = (starRingEnd ℂ) (σ x))
    (σ τ : K →+* ℂ) (x : K) (hx : ‖σ x‖ = 1) : ‖τ x‖ = 1 := by
  have h1 : σ (x * c x) = 1 := by
    rw [map_mul, h, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
    norm_num
  have h2 : x * c x = 1 := σ.injective (by rw [h1, map_one])
  have h3 : τ (x * c x) = 1 := by rw [h2, map_one]
  rw [map_mul, h, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h3
  have h4 : ‖τ x‖ ^ 2 = 1 := by exact_mod_cast h3
  nlinarith [norm_nonneg (τ x)]

/-- (2 - sqrt 3)^3 = 26 - 15 sqrt 3 has norm 1 -/
theorem unit_of_sqrt3 : (26 : ℤ) ^ 2 - 3 * 15 ^ 2 = 1 := by norm_num

/-- the polynomial of example 2 (one pair of roots on the unit circle, one real pair) -/
theorem salem_factor (x t t' : ℝ) (h1 : t + t' = 1) (h2 : t * t' = -3) :
    (x ^ 2 - t * x + 1) * (x ^ 2 - t' * x + 1) = x ^ 4 - x ^ 3 - x ^ 2 - x + 1 := by
  have h3 : (x ^ 2 - t * x + 1) * (x ^ 2 - t' * x + 1)
      = x ^ 4 - (t + t') * x ^ 3 + (2 + t * t') * x ^ 2 - (t + t') * x + 1 := by ring
  rw [h3, h1, h2]; ring

/-- per dimension, the lower bound for pairs beats the upper bound for points exactly when u > 36 v / π -/
theorem per_dimension (u v δ R : ℝ) (hv : 0 < v) (hδ : 0 < δ) (hR : 0 < R)
    (h : 36 * v / Real.pi < u) :
    9 * R ^ 2 / δ ^ 2 < u * Real.pi * R ^ 2 / (4 * v * δ ^ 2) := by
  have hp := Real.pi_pos
  have h1 : 36 * v < u * Real.pi := by rwa [div_lt_iff₀ hp] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2 : 0 < R ^ 2 * δ ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right h1 h2]

/-! ## Lesson 24b: many elements of absolute value 1 -/

/-- α / conj α always has absolute value 1 -/
theorem norm_div_conj (α : ℂ) (h : α ≠ 0) : ‖α / (starRingEnd ℂ) α‖ = 1 := by
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr h)]

/-- (3 + 4i)/5, (-2 + sqrt(-5))/3, (-7 + 3 sqrt(-23))/16 have absolute value 1 -/
theorem three_unit_elements : 3 ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ 2 ^ 2 + 5 * 1 ^ 2 = 3 ^ 2 ∧
    7 ^ 2 + 23 * 3 ^ 2 = 16 ^ 2 := by norm_num

/-- the four roots of x^4 - x^2 + 1 modulo 13 -/
theorem roots_mod_13 : ∀ x : Fin 13, (x.val ^ 4 + 1) % 13 = x.val ^ 2 % 13 ↔
    (x.val = 2 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 11) := by decide

/-- the two absolute values of 2 - ζ₁₂ multiply to the norm 13 -/
theorem norm_two_sub_zeta : (5 - 2 * Real.sqrt 3) * (5 + 2 * Real.sqrt 3) = 13 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- the classes 2a - 3 modulo 3 for a = 0, 1, 2, 3: two ideals in the trivial class -/
theorem classes_k3 : ((List.range 4).map fun a => (2 * a + 3 * 3 - 3) % 3) = [0, 2, 1, 0] := by decide

/-- the condition of lesson 24a in terms of the root discriminant r -/
theorem parameter_condition (r k : ℝ) (hr : 0 < r) (h : 18 * r ^ 3 / Real.pi < k + 1) :
    36 * (r / 2) / Real.pi < (k + 1) / r ^ 2 := by
  have hp := Real.pi_pos
  rw [div_lt_iff₀ hp] at h
  rw [div_lt_div_iff₀ hp (by positivity)]
  nlinarith

/-! ## Lesson 24c: the tower and the constants -/

theorem ramified_primes : 3 * 5 * 7 * 11 * 13 * 17 = 255255 ∧ 2 * 255255 = 510510 := by norm_num

/-- 5, 13, 17, 21, 33 and -1 are squares modulo 101 -/
theorem squares_mod_101 : 45 ^ 2 % 101 = 5 ∧ 35 ^ 2 % 101 = 13 ∧ 44 ^ 2 % 101 = 17 ∧
    18 ^ 2 % 101 = 21 ∧ 29 ^ 2 % 101 = 33 ∧ (10 ^ 2 + 1) % 101 = 0 := by norm_num

/-- 17 is not a square modulo 29 -/
theorem seventeen_mod_29 : ∀ x : Fin 29, x.val ^ 2 % 29 ≠ 17 := by decide

/-- the value of 1 - 5t + 6t^2 at t = 2/5 is negative -/
theorem gs_polynomial : (1 : ℚ) - 5 * (2 / 5) + 6 * (2 / 5) ^ 2 = -1 / 25 := by norm_num

/-- Golod-Shafarevich, last step, general form: positivity at t = 2/d forces r > d^2/4 -/
theorem gs_general (d r : ℝ) (hd : 0 < d) (h : 0 < 1 - d * (2 / d) + r * (2 / d) ^ 2) :
    d ^ 2 / 4 < r := by
  have h1 : 1 - d * (2 / d) + r * (2 / d) ^ 2 = (4 * r - d ^ 2) / d ^ 2 := by
    field_simp
    ring
  rw [h1] at h
  have h2 : 0 < 4 * r - d ^ 2 := by
    by_contra hc
    have := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (sq_nonneg d)
    linarith
  linarith

/-- Golod-Shafarevich for 5 generators and 6 relations: the dimensions grow at least like 3^n,
so they cannot be bounded by the order of a finite group. -/
theorem gs_five_six (b : ℕ → ℤ) (h0 : b 0 = 0) (h1 : b 1 = 1)
    (h : ∀ n, 1 + 5 * b (n + 1) - 6 * b n ≤ b (n + 2)) :
    ∀ n, (3 : ℤ) ^ n ≤ b (n + 1) - 2 * b n ∧ 0 ≤ b n := by
  intro n
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    obtain ⟨h2, h3⟩ := ih
    have h4 := h n
    have h5 : (0 : ℤ) < 3 ^ n := by positivity
    refine ⟨?_, by linarith⟩
    rw [pow_succ]
    show 3 ^ n * 3 ≤ b (n + 2) - 2 * b (n + 1)
    linarith

/-- the Klein four group: dimensions 1, 3, 4, 4 satisfy the recursion with d = 2, r = 3 -/
theorem klein_four : (1 + 2 * 1 - 3 * 0 ≤ (3 : ℤ)) ∧ (1 + 2 * 3 - 3 * 1 ≤ (4 : ℤ)) ∧
    (1 + 2 * 4 - 3 * 3 ≤ (4 : ℤ)) := by norm_num

/-- the integer k + 1 of the disproof: the first integer above 18 * 510510^3 / π -/
theorem value_of_k : (762316628416213961 : ℝ) < 18 * 510510 ^ 3 / Real.pi ∧
    18 * 510510 ^ 3 / Real.pi < (762316628416213962 : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- the budget of Golod-Shafarevich in the two constructions -/
theorem budgets : (6 : ℚ) ≤ 5 ^ 2 / 4 ∧ ¬ ((5 : ℚ) ≤ 4 ^ 2 / 4) ∧ ((13 + 22 + 1 : ℚ) = 12 ^ 2 / 4) := by
  norm_num

end UnitDistanceLessons
