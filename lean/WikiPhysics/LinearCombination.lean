import Mathlib

/-!
# Linear combination — צירוף ליניארי

* `two_dim`, `three_dim`: the worked systems have exactly the stated solutions; `dependent`, `not_in_span`: (1,2,3), (4,5,6), (7,8,9) and (1,2,4).
* `unique_iff_independent`: in any vector space, two vectors have unique coefficients iff only the trivial combination is zero.
* `constant_not_combination`: the constant 3 is not a combination of cos t and sin t.
* `poly_yes`, `poly_no`: x² − 1 is a combination of 1, x+1, x²+x+1 and x³ − 1 is not.
* `propane`, `bezout`, `least_squares`, `error_sum`: worked numbers.

No experimental axiom: this is pure mathematics.
**Not checked:** convergence of Fourier series, the general theorem on n + 1 vectors.
-/

namespace WikiPhysics.LinearCombination

theorem two_dim (a b : ℝ) : (a * 2 + b * 1 = 8 ∧ a * 1 + b * 3 = 9) ↔ (a = 3 ∧ b = 2) := by
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; norm_num

theorem three_dim (a b d : ℝ) : (a + d = 3 ∧ b + d = 5 ∧ a + b = 4) ↔ (a = 1 ∧ b = 3 ∧ d = 2) := by
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

theorem dependent : (1 : ℤ) - 2 * 4 + 7 = 0 ∧ (2 : ℤ) - 2 * 5 + 8 = 0 ∧ (3 : ℤ) - 2 * 6 + 9 = 0 := by norm_num

theorem not_in_span : ¬ ∃ a b : ℝ, a * 1 + b * 4 = 1 ∧ a * 2 + b * 5 = 2 ∧ a * 3 + b * 6 = 4 := by
  rintro ⟨a, b, h1, h2, h3⟩; linarith

theorem unique_iff_independent {V : Type*} [AddCommGroup V] [Module ℝ V] (u v : V) :
    (∀ a b a' b' : ℝ, a • u + b • v = a' • u + b' • v → a = a' ∧ b = b') ↔ (∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) := by
  constructor
  · intro h a b hab
    exact h a b 0 0 (by simpa using hab)
  · intro h a b a' b' hab
    have h1 : (a - a') • u + (b - b') • v = 0 := by
      have h2 : (a - a') • u + (b - b') • v = (a • u + b • v) - (a' • u + b' • v) := by
        rw [sub_smul, sub_smul]; abel
      rw [h2, hab, sub_self]
    obtain ⟨p, q⟩ := h _ _ h1
    constructor <;> linarith

theorem constant_not_combination : ¬ ∃ a b : ℝ, ∀ t : ℝ, a * Real.cos t + b * Real.sin t = 3 := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h1 := h Real.pi
  simp at h0 h1
  linarith

theorem poly_yes (x : ℝ) : x ^ 2 - 1 = (-1) * 1 + (-1) * (x + 1) + 1 * (x ^ 2 + x + 1) := by ring

theorem poly_no : ¬ ∃ a b d : ℝ, ∀ x : ℝ, x ^ 3 - 1 = a * 1 + b * (x + 1) + d * (x ^ 2 + x + 1) := by
  rintro ⟨a, b, d, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num at h0 h1 h2 h3
  linarith

/-- C₃H₈ + 5 O₂ → 3 CO₂ + 4 H₂O, counts of C, H, O -/
theorem propane : (1 * 3 : ℕ) = 3 * 1 ∧ (1 * 8 : ℕ) = 4 * 2 ∧ (5 * 2 : ℕ) = 3 * 2 + 4 * 1 := by norm_num

theorem bezout : (6 : ℤ) = 12 * (-2) + 30 * 1 ∧ ∀ x y : ℤ, (6 : ℤ) ∣ 12 * x + 30 * y := by
  refine ⟨by norm_num, fun x y => ⟨2 * x + 5 * y, by ring⟩⟩

/-- the residuals (−1/6, 1/3, −1/6) are orthogonal to (1,1,1) and (0,1,2) -/
theorem least_squares : (1 - (7 / 6 + 0)) + (3 - (7 / 6 + 3 / 2)) + (4 - (7 / 6 + 2 * (3 / 2))) = (0 : ℚ) ∧
    0 * (1 - 7 / 6) + 1 * (3 - (7 / 6 + 3 / 2)) + 2 * (4 - (7 / 6 + 2 * (3 / 2))) = (0 : ℚ) := by norm_num

theorem error_sum : (0.72 : ℝ) ^ 2 < (2 * 0.3) ^ 2 + 0.4 ^ 2 ∧ ((2 * 0.3) ^ 2 + 0.4 ^ 2 : ℝ) < 0.722 ^ 2 := by norm_num

end WikiPhysics.LinearCombination
