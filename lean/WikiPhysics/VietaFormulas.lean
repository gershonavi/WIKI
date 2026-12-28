import Mathlib

/-!
# Vieta's formulas — נוסחאות ויאטה

* `quadratic`: two distinct roots of a x² + b x + c satisfy r₁ + r₂ = −b/a and r₁ r₂ = c/a (no factorisation assumed); `cubic`: the three relations from the factorisation.
* `general_expansion`: Mathlib's expansion of ∏ (X + r) in elementary symmetric polynomials.
* `newton_p2`, `newton_p3`: power sums; `recurrence`: p_{k+3} = 2 p_{k+1} + 5 p_k for x³ − 2x − 5.
* `mod_eight`: x² − 1 has the roots 1, 3, 5, 7 modulo 8 and 1 + 3 ≠ 0.
* `trace_det`, `chord_midpoint`, `elliptic_sum`; `small_root`: for x² − 10⁸x + 1 the root r₂ = 1/r₁ lies
  between 1e−8 and 1.00000002e−8, given only that r₁ is between 10⁸ − 1 and 10⁸.

Pure mathematics; no experimental axiom. **Not checked:** Euler's infinite product, the fundamental theorem on symmetric polynomials.
-/

namespace WikiPhysics.VietaFormulas

noncomputable section

theorem quadratic (a b c r s : ℝ) (ha : a ≠ 0) (h1 : a * r ^ 2 + b * r + c = 0) (h2 : a * s ^ 2 + b * s + c = 0) (hrs : r ≠ s) :
    r + s = -b / a ∧ r * s = c / a := by
  have h3 : (r - s) * (a * (r + s) + b) = 0 := by linear_combination h1 - h2
  have h4 : a * (r + s) + b = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (sub_eq_zero.mp h) hrs
    · exact h
  constructor
  · rw [eq_div_iff ha]; linear_combination h4
  · rw [eq_div_iff ha]; linear_combination r * h4 - h1

theorem cubic (x r s t : ℝ) : (x - r) * (x - s) * (x - t) = x ^ 3 - (r + s + t) * x ^ 2 + (r * s + r * t + s * t) * x - r * s * t := by ring

theorem general_expansion {R : Type*} [CommRing R] (m : Multiset R) :
    (m.map fun r => Polynomial.X + Polynomial.C r).prod =
      ∑ j ∈ Finset.range (Multiset.card m + 1), Polynomial.C (m.esymm j) * Polynomial.X ^ (Multiset.card m - j) :=
  Multiset.prod_X_add_C_eq_sum_esymm m

theorem newton_p2 (r s t : ℝ) : r ^ 2 + s ^ 2 + t ^ 2 = (r + s + t) * (r + s + t) - 2 * (r * s + r * t + s * t) := by ring

theorem newton_p3 (r s t : ℝ) : r ^ 3 + s ^ 3 + t ^ 3 =
    (r + s + t) * (r ^ 2 + s ^ 2 + t ^ 2) - (r * s + r * t + s * t) * (r + s + t) + 3 * (r * s * t) := by ring

theorem recurrence (r s t : ℝ) (k : ℕ) (h1 : r ^ 3 = 2 * r + 5) (h2 : s ^ 3 = 2 * s + 5) (h3 : t ^ 3 = 2 * t + 5) :
    r ^ (k + 3) + s ^ (k + 3) + t ^ (k + 3) = 2 * (r ^ (k + 1) + s ^ (k + 1) + t ^ (k + 1)) + 5 * (r ^ k + s ^ k + t ^ k) := by
  linear_combination r ^ k * h1 + s ^ k * h2 + t ^ k * h3

theorem no_solving : (5 ^ 2 - 2 * 3 : ℚ) = 19 ∧ (5 ^ 2 - 4 * 3 : ℚ) = 13 ∧ ((1 + 2 + 3 : ℚ) = 6 ∧ (1 * 2 + 1 * 3 + 2 * 3 : ℚ) = 11) := by norm_num

theorem mod_eight : (∀ x : ZMod 8, x ^ 2 - 1 = 0 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧ (1 + 3 : ZMod 8) ≠ 0 ∧ (1 + 7 : ZMod 8) = 0 ∧ (3 + 5 : ZMod 8) = 0 := by
  decide

theorem trace_det (a b c d x : ℝ) : (a - x) * (d - x) - b * c = x ^ 2 - (a + d) * x + (a * d - b * c) := by ring

/-- chord y = m x + k of the parabola y = x² -/
theorem chord_midpoint (m k r s : ℝ) (h1 : r ^ 2 = m * r + k) (h2 : s ^ 2 = m * s + k) (hrs : r ≠ s) : r + s = m := by
  have h3 : (r - s) * (r + s - m) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hrs
  · linarith

theorem elliptic_sum (A B m k x : ℝ) : x ^ 3 + A * x + B - (m * x + k) ^ 2 = x ^ 3 - m ^ 2 * x ^ 2 + (A - 2 * m * k) * x + (B - k ^ 2) := by ring

/-- the naive formula in double precision returns 7.45e−9 -/
theorem small_root (r : ℝ) (h1 : 1e8 - 1 < r) (h2 : r < 1e8) : (1e-8 : ℝ) < 1 / r ∧ 1 / r < (1.00000002e-8 : ℝ) := by
  have h0 : (0 : ℝ) < r := lt_trans (by norm_num) h1
  constructor
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; linarith

end

end WikiPhysics.VietaFormulas
