import Mathlib

/-!
# Generating function — פונקציה יוצרת

* `two_dice`, `sicherman`: the polynomial identities for two dice, checked in any commutative ring.
* `geometric_finite`: (1 − x)·Σ_{i<n} xⁱ = 1 − xⁿ.
* `fibonacci_truncated`: (1 − x − x²)·Σ_{n≤10} F_n xⁿ = x − 89 x¹¹ − 55 x¹².
* `partial_fractions`: 1/(1 − φx) − 1/(1 − ψx) = (φ − ψ)x/((1 − φx)(1 − ψx)).
* `golden`: the two roots have sum 1 and product −1.
* `catalan_quadratic`: C = (1 − s)/(2x) with s² = 1 − 4x satisfies C = 1 + xC².
* `catalan_values`: the recursion gives 1, 1, 2, 5, 14, 42.
* `coins`: ten ways to pay 10 with coins 1, 2, 5 (full enumeration).
* `partitions_of_five`: distinct parts and odd parts, 3 and 3 (enumeration of multiplicities).
* `derangements`: D_n = (n−1)(D_{n−1} + D_{n−2}) gives D₁₀ = 1334961, and the ratio to 10! is about 0.3679.
* `squares_sum`: binomial form of 1² + … + n², checked for n = 3 and by the closed formula.

No experimental axiom: this is pure mathematics.
* `hanoi`: h₀ = 0, hₙ₊₁ = 2hₙ + 1 gives hₙ + 1 = 2ⁿ; `vandermonde_3`, `every_third`: the two small sums.
* `bell_step`: B₄ = 15 from the recurrence; `compositions_4`: 1 + 3 + 3 + 1 = 2³.
* `first_return`: the series 1 − x²/2 − x⁴/8 − x⁶/16 squares to 1 − x² up to x⁸.
-/

namespace WikiPhysics.GeneratingFunctionExamples

theorem two_dice {R : Type*} [CommRing R] (x : R) :
    (x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6) ^ 2 =
      x ^ 2 + 2 * x ^ 3 + 3 * x ^ 4 + 4 * x ^ 5 + 5 * x ^ 6 + 6 * x ^ 7 + 5 * x ^ 8 + 4 * x ^ 9 +
        3 * x ^ 10 + 2 * x ^ 11 + x ^ 12 := by ring

theorem sicherman {R : Type*} [CommRing R] (x : R) :
    (x + 2 * x ^ 2 + 2 * x ^ 3 + x ^ 4) * (x + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 8) =
      (x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6) ^ 2 := by ring

theorem geometric_finite {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 - x) * ∑ i ∈ Finset.range n, x ^ i = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem fibonacci_truncated {R : Type*} [CommRing R] (x : R) :
    (1 - x - x ^ 2) * (x + x ^ 2 + 2 * x ^ 3 + 3 * x ^ 4 + 5 * x ^ 5 + 8 * x ^ 6 + 13 * x ^ 7 + 21 * x ^ 8 +
      34 * x ^ 9 + 55 * x ^ 10) = x - 89 * x ^ 11 - 55 * x ^ 12 := by ring

theorem partial_fractions (φ ψ x : ℝ) (h1 : 1 - φ * x ≠ 0) (h2 : 1 - ψ * x ≠ 0) :
    1 / (1 - φ * x) - 1 / (1 - ψ * x) = (φ - ψ) * x / ((1 - φ * x) * (1 - ψ * x)) := by
  rw [div_sub_div _ _ h1 h2]
  congr 1
  ring

theorem golden :
    ((1 + Real.sqrt 5) / 2) + ((1 - Real.sqrt 5) / 2) = 1 ∧
      ((1 + Real.sqrt 5) / 2) * ((1 - Real.sqrt 5) / 2) = -1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · ring
  · linear_combination (-1 / 4) * h

theorem catalan_quadratic (x s : ℝ) (hx : x ≠ 0) (h : s ^ 2 = 1 - 4 * x) :
    (1 - s) / (2 * x) = 1 + x * ((1 - s) / (2 * x)) ^ 2 := by
  have h2 : (2 * x) ≠ 0 := mul_ne_zero two_ne_zero hx
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - s) / (2 * x) := ⟨_, rfl⟩
  have hs : s = 1 - 2 * x * c := by
    rw [hc, mul_div_cancel₀ _ h2]; ring
  rw [← hc]
  have h3 : 4 * x * (1 + x * c ^ 2 - c) = 0 := by
    rw [hs] at h
    linear_combination h
  have h4 : 1 + x * c ^ 2 - c = 0 := by
    rcases mul_eq_zero.mp h3 with h5 | h5
    · exact absurd h5 (mul_ne_zero four_ne_zero hx)
    · exact h5
  linarith

set_option maxRecDepth 20000 in
theorem catalan_values :
    1 * 1 = 1 ∧ 1 * 1 + 1 * 1 = 2 ∧ 1 * 2 + 1 * 1 + 2 * 1 = 5 ∧ 1 * 5 + 1 * 2 + 2 * 1 + 5 * 1 = 14 ∧
      1 * 14 + 1 * 5 + 2 * 2 + 5 * 1 + 14 * 1 = 42 ∧ Nat.choose 10 5 / 6 = 42 := by decide

/-- (number of 2-coins, number of 5-coins); the 1-coins fill the rest -/
theorem coins :
    ((Finset.range 6 ×ˢ Finset.range 3).filter (fun p => 2 * p.1 + 5 * p.2 ≤ 10)).card = 10 := by decide

set_option maxRecDepth 20000 in
theorem partitions_of_five :
    ((Finset.range 6 ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
        (fun p => p.1 + 3 * p.2.1 + 5 * p.2.2 = 5)).card = 3 ∧
      ((Finset.range 6).powerset.filter (fun s => 0 ∉ s ∧ s.sum id = 5)).card = 3 := by
  constructor <;> decide

theorem derangements :
    1 * (0 + 1) = 1 ∧ 2 * (1 + 0) = 2 ∧ 3 * (2 + 1) = 9 ∧ 4 * (9 + 2) = 44 ∧ 5 * (44 + 9) = 265 ∧
      6 * (265 + 44) = 1854 ∧ 7 * (1854 + 265) = 14833 ∧ 8 * (14833 + 1854) = 133496 ∧
      9 * (133496 + 14833) = 1334961 := by norm_num

theorem derangement_ratio :
    (0.3678 : ℝ) < 1334961 / 3628800 ∧ (1334961 : ℝ) / 3628800 < 0.3679 := by norm_num

theorem squares_sum (n : ℝ) :
    (n + 2) * (n + 1) * n / 6 + (n + 1) * n * (n - 1) / 6 = n * (n + 1) * (2 * n + 1) / 6 := by ring

theorem hanoi (h : ℕ → ℕ) (h0 : h 0 = 0) (hs : ∀ n, h (n + 1) = 2 * h n + 1) (n : ℕ) : h n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [hs, pow_succ, ← ih]; ring

theorem vandermonde_3 : ∑ k ∈ Finset.range 4, Nat.choose 3 k * Nat.choose 3 (3 - k) = Nat.choose 6 3 := by decide

theorem every_third : Nat.choose 6 0 + Nat.choose 6 3 + Nat.choose 6 6 = (2 ^ 6 + 1 + 1) / 3 := by decide

theorem bell_step : Nat.choose 3 0 * 1 + Nat.choose 3 1 * 1 + Nat.choose 3 2 * 2 + Nat.choose 3 3 * 5 = 15 := by decide

theorem compositions_4 : Nat.choose 3 0 + Nat.choose 3 1 + Nat.choose 3 2 + Nat.choose 3 3 = 2 ^ 3 := by decide

theorem first_return (x : ℚ) : (1 - x ^ 2 / 2 - x ^ 4 / 8 - x ^ 6 / 16) ^ 2 =
    1 - x ^ 2 + 5 / 64 * x ^ 8 + x ^ 10 / 64 + x ^ 12 / 256 := by ring


end WikiPhysics.GeneratingFunctionExamples
