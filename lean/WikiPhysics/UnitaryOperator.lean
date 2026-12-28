import Mathlib

/-!
# Unitary operator — אופרטור אוניטרי

* `norm_gives_inner`: a linear map that preserves norms preserves inner products (Mathlib's linear isometries).
* `eigenvalue_on_circle`: U v = λ v with ‖U v‖ = ‖v‖, v ≠ 0 gives ‖λ‖ = 1.
* `shift_isometry`, `shift_not_onto`: the one-sided shift on sequences has a left inverse and misses the sequences with x₀ ≠ 0.
* `translation_preserves`: ∫ g(x − a) dx = ∫ g(x) dx.
* `two_level`: the columns of U(t) have length 1 and are orthogonal; `euler_growth`, `cayley_unitary`: the numerical steps; `growth_500`.
* `no_cloning`: z = z² forces z = 0 or 1. `ergodic_bound`: |λᴺ − 1| ≤ 2 on the unit circle.

Pure mathematics; no experimental axiom. **Not checked:** the spectral theorem, Stone's theorem, Plancherel's theorem.
-/

namespace WikiPhysics.UnitaryOperator

noncomputable section

theorem norm_gives_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H) (x y : H) :
    inner ℂ (U x) (U y) = inner ℂ x y := U.inner_map_map x y

theorem eigenvalue_on_circle {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (U : H → H) (hU : ∀ x, ‖U x‖ = ‖x‖) (l : ℂ) (v : H)
    (hv : v ≠ 0) (h : U v = l • v) : ‖l‖ = 1 := by
  have h1 := hU v
  rw [h, norm_smul] at h1
  have h2 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h3 : (‖l‖ - 1) * ‖v‖ = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · exact absurd h4 h2

def shift (x : ℕ → ℂ) : ℕ → ℂ := fun n => if n = 0 then 0 else x (n - 1)
def back (x : ℕ → ℂ) : ℕ → ℂ := fun n => x (n + 1)

theorem shift_isometry (x : ℕ → ℂ) : back (shift x) = x := by
  funext n; simp [back, shift]

theorem shift_not_onto (y : ℕ → ℂ) (hy : y 0 ≠ 0) : ¬ ∃ x, shift x = y := by
  rintro ⟨x, hx⟩
  apply hy
  rw [← hx]; simp [shift]

theorem translation_preserves (g : ℝ → ℝ) (a : ℝ) : ∫ x, g (x - a) = ∫ x, g x :=
  MeasureTheory.integral_sub_right_eq_self g a

theorem two_level (t : ℝ) : Real.cos t ^ 2 + (-Real.sin t) ^ 2 = 1 ∧
    ((Real.cos t : ℂ) * (-(Complex.I * Real.sin t)) + (Complex.I * Real.sin t) * Real.cos t) = 0 := by
  constructor
  · have := Real.sin_sq_add_cos_sq t; linarith
  · ring

theorem euler_growth (x : ℝ) : Complex.normSq (1 - Complex.I * x) = 1 + x ^ 2 := by
  simp [Complex.normSq_apply]; ring

theorem cayley_unitary (x : ℝ) : Complex.normSq (1 - Complex.I * x) / Complex.normSq (1 + Complex.I * x) = 1 := by
  have h1 : Complex.normSq (1 - Complex.I * x) = 1 + x ^ 2 := euler_growth x
  have h2 : Complex.normSq (1 + Complex.I * x) = 1 + x ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [h1, h2, div_self (by positivity)]

theorem growth_500 : (144 : ℝ) < 1.01 ^ 500 ∧ (1.01 : ℝ) ^ 500 < 145 := by
  have e : (1.01 : ℝ) ^ 500 = (1.01 ^ 100) ^ 5 := by rw [← pow_mul]
  have h1 : (2.7048 : ℝ) < 1.01 ^ 100 := by norm_num
  have h2 : (1.01 : ℝ) ^ 100 < 2.7049 := by norm_num
  rw [e]
  constructor
  · exact lt_trans (by norm_num) (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (5 : ℕ) ≠ 0))
  · exact lt_trans (pow_lt_pow_left₀ h2 (by positivity) (by norm_num : (5 : ℕ) ≠ 0)) (by norm_num)

theorem no_cloning (z : ℂ) (h : z = z ^ 2) : z = 0 ∨ z = 1 := by
  have h1 : z * (z - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (by linear_combination h2)

theorem ergodic_bound (l : ℂ) (n : ℕ) (h : ‖l‖ = 1) : ‖l ^ n - 1‖ ≤ 2 := by
  calc ‖l ^ n - 1‖ ≤ ‖l ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, h, norm_one]; norm_num

end

end WikiPhysics.UnitaryOperator
