import Mathlib

/-!
# Transcendental number — מספר טרנסצנדנטי

* `liouville_number`: Σ 10^(−k!) is transcendental (Mathlib); `exists_transcendental`.
* `one_of_two`: if x is transcendental, then x + y or x·y is transcendental. The article uses it for e and π.
* `square_transcendental`, `translate`: x² and x + a (a algebraic) stay transcendental.
* `hermite_derivative_*`: F − F' = f for the polynomials with p = 2 and p = 3; `hermite_values`: F(0) and F(1) for p = 2, 3, 4.
* `hermite_two`, `hermite_three`: |e F(0) − F(1)| is smaller than 1 (from Mathlib's bounds on e).
* `log_two_three`: 2^a = 3^b only for b = 0, so log₂ 3 is irrational.
* `sqrt_sum`, `cos_twenty`: the two algebraic examples. `closest_fractions`: p² − 2q² = ±1.

Pure mathematics, so no experimental axiom. **Not proved here:** the transcendence of e and π, Lindemann–Weierstrass, Gelfond–Schneider, Baker.
-/

namespace WikiPhysics.TranscendentalNumberMain

theorem liouville_number : Transcendental ℤ (liouvilleNumber 10) := transcendental_liouvilleNumber (by norm_num)

theorem exists_transcendental : ∃ x : ℝ, Transcendental ℤ x := ⟨_, liouville_number⟩

theorem one_of_two (x y : ℝ) (hx : Transcendental ℚ x) : Transcendental ℚ (x + y) ∨ Transcendental ℚ (x * y) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  have hs : IsAlgebraic ℚ (x + y) := not_not.mp h1
  have hp : IsAlgebraic ℚ (x * y) := not_not.mp h2
  have h3 : IsAlgebraic ℚ ((x - y) ^ 2) := by
    have e1 : (x - y) ^ 2 = (x + y) * (x + y) - ((x * y + x * y) + (x * y + x * y)) := by ring
    rw [e1]; exact (hs.mul hs).sub ((hp.add hp).add (hp.add hp))
  have h4 : IsAlgebraic ℚ (x - y) := h3.of_pow (by norm_num)
  have h5 : IsAlgebraic ℚ (x + x) := by
    have e2 : x + x = (x + y) + (x - y) := by ring
    rw [e2]; exact hs.add h4
  have h6 : IsAlgebraic ℚ (algebraMap ℚ ℝ (1 / 2) * (x + x)) := (isAlgebraic_algebraMap (1 / 2 : ℚ)).mul h5
  have e3 : algebraMap ℚ ℝ (1 / 2) * (x + x) = x := by
    have : algebraMap ℚ ℝ (1 / 2) = (1 / 2 : ℝ) := by norm_num
    rw [this]; ring
  rw [e3] at h6
  exact hx h6

theorem square_transcendental (x : ℝ) (hx : Transcendental ℚ x) : Transcendental ℚ (x ^ 2) := fun h => hx (h.of_pow (by norm_num))

theorem translate (x a : ℝ) (hx : Transcendental ℚ x) (ha : IsAlgebraic ℚ a) : Transcendental ℚ (x + a) := fun h => by
  have h1 := h.sub ha
  rw [add_sub_cancel_right] at h1
  exact hx h1

/-- p = 2: F = x³ + x² + 3x + 3, F' = 3x² + 2x + 3 -/
theorem hermite_derivative_two (x : ℚ) : (x ^ 3 + x ^ 2 + 3 * x + 3) - (3 * x ^ 2 + 2 * x + 3) = x * (x - 1) ^ 2 := by ring

/-- p = 3 -/
theorem hermite_derivative_three (x : ℚ) : (x ^ 5 / 2 + x ^ 4 + 11 * x ^ 3 / 2 + 16 * x ^ 2 + 32 * x + 32) -
    (5 * x ^ 4 / 2 + 4 * x ^ 3 + 33 * x ^ 2 / 2 + 32 * x + 32) = x ^ 2 * (x - 1) ^ 3 / 2 := by ring

/-- p = 2: f = x(x−1)² and its derivatives at 0 and at 1 -/
theorem hermite_values_two : (0 : ℤ) + 1 + (-4) + 6 = 3 ∧ (0 : ℤ) + 0 + 2 + 6 = 8 := by norm_num

/-- p = 3: k! times the Taylor coefficients of x²(x−1)³/2 at 0 and of (1+y)²y³/2 at y = 0 -/
theorem hermite_values_three : ((-1) * 2 + 3 * 6 + (-3) * 24 + 1 * 120 : ℤ) / 2 = 32 ∧ ((1 * 6 + 2 * 24 + 1 * 120 : ℤ)) / 2 = 87 := by norm_num

theorem hermite_values_four : ((1 * 6 + (-4) * 24 + 6 * 120 + (-4) * 720 + 1 * 5040 : ℤ)) / 6 = 465 ∧ ((1 * 24 + 3 * 120 + 3 * 720 + 1 * 5040 : ℤ)) / 6 = 1264 := by norm_num

theorem hermite_two : 0 < Real.exp 1 * 3 - 8 ∧ Real.exp 1 * 3 - 8 < 0.16 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> linarith

theorem hermite_three : -0.016 < Real.exp 1 * 32 - 87 ∧ Real.exp 1 * 32 - 87 < 0 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> linarith

theorem hermite_four : 0 < Real.exp 1 * 465 - 1264 ∧ Real.exp 1 * 465 - 1264 < 0.002 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> linarith

theorem log_two_three (a b : ℕ) (h : 2 ^ a = 3 ^ b) : a = 0 := by
  by_contra ha
  have h1 : Even (2 ^ a) := (Nat.even_pow.mpr ⟨even_two, ha⟩)
  rw [h] at h1
  have h2 : Odd (3 ^ b) := Odd.pow (by decide)
  exact (Nat.not_even_iff_odd.mpr h2) h1

theorem sqrt_sum (x : ℝ) (h : (x ^ 2 - 5) ^ 2 = 24) : x ^ 4 - 10 * x ^ 2 + 1 = 0 := by linear_combination h

theorem cos_twenty (t : ℝ) (h : Real.cos (3 * t) = 1 / 2) : 8 * Real.cos t ^ 3 - 6 * Real.cos t - 1 = 0 := by
  rw [Real.cos_three_mul] at h
  linear_combination 2 * h

theorem closest_fractions : (3 : ℤ) ^ 2 - 2 * 2 ^ 2 = 1 ∧ (7 : ℤ) ^ 2 - 2 * 5 ^ 2 = -1 ∧ (17 : ℤ) ^ 2 - 2 * 12 ^ 2 = 1 ∧ (41 : ℤ) ^ 2 - 2 * 29 ^ 2 = -1 := by norm_num

/-- cutting Σ 10^(−3^k) after k = 2 leaves 10^(−27) = 1/q³ with q = 10^9 -/
theorem roth_example : (1 : ℚ) / 10 ^ 27 = 1 / (10 ^ 9) ^ 3 ∧ (1 : ℚ) / 10 + 1 / 10 ^ 3 + 1 / 10 ^ 9 = 101000001 / 10 ^ 9 := by norm_num

end WikiPhysics.TranscendentalNumberMain
