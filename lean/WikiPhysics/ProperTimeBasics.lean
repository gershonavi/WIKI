import Mathlib

/-!
# Proper time — זמן עצמי

* `interval_invariant`: (g(T−bx))² − (g(x−bT))² = T² − x² when g²(1−b²) = 1.
* `straight_is_longest`: ∫₀ᵀ √(1 − β(t)²) dt ≤ T for every continuous speed profile β.
* `cancel_radius`: 1/R − 1/r = 1/(2r) exactly when r = 3R/2.
* `inside_horizon`: 2∫₀^{π/2} sin²θ dθ = π/2.
* `east_within_error_bars`, `west_within_error_bars`: Hafele and Keating's measurements (axioms −59 ± 10 and 273 ± 7 ns, published bars)
  agree with their predictions −40 ± 23 and 275 ± 21 ns within the sum of the bars; `no_effect_excluded`.
* `journeys`, `gps_speed`, `gps_gravity`, `everest`, `galactic_centre`: the worked numbers.
-/

namespace WikiPhysics.ProperTimeBasics

theorem interval_invariant (g b T x : ℝ) (h : g ^ 2 * (1 - b ^ 2) = 1) :
    (g * (T - b * x)) ^ 2 - (g * (x - b * T)) ^ 2 = T ^ 2 - x ^ 2 := by
  linear_combination (T ^ 2 - x ^ 2) * h

theorem straight_is_longest (β : ℝ → ℝ) (hβ : Continuous β) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.sqrt (1 - β t ^ 2) ≤ T := by
  have hc : Continuous (fun t => Real.sqrt (1 - β t ^ 2)) := by fun_prop
  have h1 : ∫ t in (0 : ℝ)..T, Real.sqrt (1 - β t ^ 2) ≤ ∫ _t in (0 : ℝ)..T, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on hT (hc.intervalIntegrable 0 T) (continuous_const.intervalIntegrable 0 T)
    intro t _
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith [sq_nonneg (β t)]
  simpa using h1

theorem cancel_radius (R r : ℝ) (hR : R ≠ 0) (hr : r ≠ 0) : 1 / R - 1 / r = 1 / (2 * r) ↔ r = 3 / 2 * R := by
  rw [div_sub_div _ _ hR hr, div_eq_div_iff (mul_ne_zero hR hr) (mul_ne_zero two_ne_zero hr)]
  constructor
  · intro h
    have h1 : r * (2 * r) = r * (3 * R) := by linear_combination h
    have h2 := mul_left_cancel₀ hr h1
    linarith
  · intro h; rw [h]; ring

theorem inside_horizon : 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 2 := by
  rw [integral_sin_sq, Real.cos_pi_div_two, Real.sin_zero]
  ring

/-- nanoseconds gained by the flying clocks, eastward and westward -/
axiom east : ℝ
axiom east_bar : |east - (-59)| ≤ 10
axiom west : ℝ
axiom west_bar : |west - 273| ≤ 7

theorem east_within_error_bars : |(-40 : ℝ) - east| ≤ 23 + 10 := by
  have h := abs_le.mp east_bar
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem west_within_error_bars : |(275 : ℝ) - west| ≤ 21 + 7 := by
  have h := abs_le.mp west_bar
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem no_effect_excluded : east < 0 ∧ 0 < west := by
  have h := abs_le.mp east_bar
  have k := abs_le.mp west_bar
  constructor <;> linarith [h.2, k.1]

theorem journeys : (10 : ℝ) ^ 2 - 6 ^ 2 = 8 ^ 2 ∧ (10 : ℝ) ^ 2 - 8 ^ 2 = 6 ^ 2 ∧ (0.49 : ℝ) < 3600 / 7247 ∧ (3600 : ℝ) / 7247 < 0.50 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem gps_speed : (7.2 : ℝ) < 3874 ^ 2 / (2 * 299792458 ^ 2) * 86400 * 1e6 ∧
    (3874 : ℝ) ^ 2 / (2 * 299792458 ^ 2) * 86400 * 1e6 < 7.3 := by constructor <;> norm_num

theorem gps_gravity : (45.7 : ℝ) < 3.986004e14 / 299792458 ^ 2 * (1 / 6.371e6 - 1 / 2.656e7) * 86400 * 1e6 ∧
    (3.986004e14 : ℝ) / 299792458 ^ 2 * (1 / 6.371e6 - 1 / 2.656e7) * 86400 * 1e6 < 45.8 := by constructor <;> norm_num

theorem everest : (30 : ℝ) < 9.81 * 8848 / 299792458 ^ 2 * 3.15576e7 * 1e6 ∧
    (9.81 : ℝ) * 8848 / 299792458 ^ 2 * 3.15576e7 * 1e6 < 31 := by constructor <;> norm_num

theorem galactic_centre : (66 : ℝ) < Real.pi * (4.3e6 * 4.9255e-6) ∧ Real.pi * (4.3e6 * 4.9255e-6) < (67 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> norm_num <;> linarith

end WikiPhysics.ProperTimeBasics
