import WikiPhysics.Basic
import WikiPhysics.TimeInPhysics

/-!
# Spacetime interval — מרווח (תורת היחסות)

Units with c = 1.

* `interval_invariant`: the interval is unchanged by a boost with γ²(1 − β²) = 1; `boost_example`: (5, 3) → (13/3, −5/3) at
  β = 4/5, both with interval 16.
* `proper_time`: for `x = v t`, `t² − x² = t²(1 − v²)`.
* `simultaneous_frame`: a spacelike pair (0 ≤ t < x) has a frame with |β| < 1 and Δt' = 0; `order_reversal`: a faster frame
  reverses the order; `timelike_order`: for a timelike pair with t > 0 no frame with |β| < 1 does.
* `reverse_triangle`: `√(t₁² − x²) + √(t₂² − x²) ≤ t₁ + t₂`; `twins`: 4 + 4 = 8 < 10.
* `hyperbola`: `(s cosh φ)² − (s sinh φ)² = s²`.

**Experimental axiom**: the dilated muon lifetime 64.419 ± 0.058 µs (Bailey et al. 1977, published bar), taken from the module
`TimeInPhysics`. `muon_within_error_bar`: proper time = lab time/γ with γ = 29.327 gives a rest lifetime within 0.003 µs
of 2.19698 µs for every value in the bar.

**Not checked:** the argument from the constancy of the speed of light, and the general-relativistic section.
-/

namespace WikiPhysics.SpacetimeInterval

open Real

noncomputable section

theorem interval_invariant (g b t x : ℝ) (h : g ^ 2 * (1 - b ^ 2) = 1) :
    (g * (t - b * x)) ^ 2 - (g * (x - b * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * h

theorem boost_example :
    (5 / 3 : ℝ) ^ 2 * (1 - (4 / 5) ^ 2) = 1 ∧ (5 / 3 : ℝ) * (5 - 4 / 5 * 3) = 13 / 3 ∧
    (5 / 3 : ℝ) * (3 - 4 / 5 * 5) = -(5 / 3) ∧ (13 / 3 : ℝ) ^ 2 - (-(5 / 3)) ^ 2 = 16 ∧ (5 : ℝ) ^ 2 - 3 ^ 2 = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem proper_time (t v : ℝ) : t ^ 2 - (v * t) ^ 2 = t ^ 2 * (1 - v ^ 2) := by ring

theorem simultaneous_frame (t x : ℝ) (h0 : 0 ≤ t) (h : t < x) :
    0 ≤ t / x ∧ t / x < 1 ∧ t - t / x * x = 0 := by
  have hx : 0 < x := by linarith
  refine ⟨by positivity, by rw [div_lt_one hx]; exact h, ?_⟩
  rw [div_mul_cancel₀ t hx.ne']; ring

theorem order_reversal (t x b : ℝ) (hx : 0 < x) (hb : t / x < b) : t - b * x < 0 := by
  rw [div_lt_iff₀ hx] at hb; linarith

theorem timelike_order (t x b : ℝ) (ht : 0 < t) (h : |x| < t) (hb : |b| < 1) : 0 < t - b * x := by
  have h1 : b * x ≤ |b| * |x| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |b| * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hb.le (abs_nonneg x)
  linarith

theorem reverse_triangle (t1 t2 x : ℝ) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) :
    Real.sqrt (t1 ^ 2 - x ^ 2) + Real.sqrt (t2 ^ 2 - x ^ 2) ≤ t1 + t2 := by
  have key : ∀ t : ℝ, 0 ≤ t → Real.sqrt (t ^ 2 - x ^ 2) ≤ t := by
    intro t ht
    rw [Real.sqrt_le_left ht]
    nlinarith [sq_nonneg x]
  linarith [key t1 h1, key t2 h2]

theorem twins : (4 : ℝ) ^ 2 = 5 ^ 2 - 3 ^ 2 ∧ (4 : ℝ) + 4 < 10 := by constructor <;> norm_num

theorem hyperbola (s φ : ℝ) : (s * Real.cosh φ) ^ 2 - (s * Real.sinh φ) ^ 2 = s ^ 2 := by
  have h := Real.cosh_sq_sub_sinh_sq φ
  linear_combination s ^ 2 * h

/-- 0.9 c, 5 years each way: `2·√(25 − 4.5²)` lies between 4.35 and 4.36. -/
theorem fast_twin : (4.35 / 2 : ℝ) ^ 2 < 5 ^ 2 - 4.5 ^ 2 ∧ (5 : ℝ) ^ 2 - 4.5 ^ 2 < (4.36 / 2) ^ 2 := by
  constructor <;> norm_num

theorem muon_within_error_bar : |TimeInPhysics.tau_muon / 29.327 - 2.19698| < 0.003 := by
  obtain ⟨a, b⟩ := TimeInPhysics.tau_muon_measured
  rw [abs_lt]
  constructor
  · have : 2.19398 < TimeInPhysics.tau_muon / 29.327 := by
      rw [lt_div_iff₀ (by norm_num)]; linarith
    linarith
  · have : TimeInPhysics.tau_muon / 29.327 < 2.19998 := by
      rw [div_lt_iff₀ (by norm_num)]; linarith
    linarith

end

end WikiPhysics.SpacetimeInterval
