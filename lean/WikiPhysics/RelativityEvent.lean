import WikiPhysics.Basic

/-!
# Event in relativity (מאורע), units with c = 1

Exact statements:
* `interval`: the Lorentz transformation keeps `t² - x²`;
* `order`: if `|x| ≤ t` (a signal not faster than light) and `|v| < 1`, then `t - v x ≥ 0`: no observer reverses the order;
* `reversed`: for a spacelike pair the velocity `v = t/x` makes the two events simultaneous;
* `radar`, `beacons`, `train`: worked numbers.

Experiment (axiom, OPERA, JHEP 10 (2012) 093, corrected result):
* `dv`: (v - c)/c = (2.7 ± 3.1 ± 3.4)e-6; the bar 6.5e-6 is the linear sum of the two (our choice). Values from memory.
* `light_speed_within_error_bar`: zero lies in the bar; `first_claim_outside_error_bar`: the value 2.5e-5 announced in 2011
  does not.
-/

namespace WikiPhysics.RelativityEvent

noncomputable section

theorem interval (t x v g : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    (g * (t - v * x)) ^ 2 - (g * (x - v * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * hg

theorem order (t x v : ℝ) (h : |x| ≤ t) (hv : |v| < 1) : 0 ≤ t - v * x := by
  have h1 : v * x ≤ |v| * |x| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |v| * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hv.le (abs_nonneg x)
  linarith

theorem reversed (t x : ℝ) (hx : 0 < x) (ht : 0 < t) (h : t < x) :
    t - t / x * x = 0 ∧ |t / x| < 1 := by
  constructor
  · field_simp
    try ring
  · rw [abs_of_pos (div_pos ht hx), div_lt_one hx]; exact h

/-- two beacons, km and ms, c = 300 km/ms -/
theorem beacons (t x : ℝ) (h1 : x = 300 * t) (h2 : 600 - x = 300 * (t - 0.6)) : t = 1.3 ∧ x = 390 := by
  constructor <;> linarith

/-- lightning at both ends of a 600 m platform seen from a train at 0.6 c, γ = 5/4 -/
theorem train : (5 / 4 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 ∧ (5 / 4 * (0 - 0.6 * 300) : ℝ) = -225 ∧
    (5 / 4 * (0 - 0.6 * (-300)) : ℝ) = 225 ∧ (5 / 4 * (300 - 0.6 * 0) : ℝ) = 375 ∧
    (5 / 4 * (0 - 0.6 * 300) : ℝ) = -225 ∧ (450 ^ 2 - 750 ^ 2 : ℝ) = -600 ^ 2 := by norm_num

/-- supernova: 3 hours in 168 000 years -/
theorem supernova : (3 / (168000 * 8766) : ℝ) < 2.1e-9 ∧ (4 : ℝ) < 168000 * 2.5e-5 := by norm_num

/-! ## Neutrinos -/

axiom dv : ℝ
axiom dv_bar : (pm 2.7e-6 6.5e-6).mem dv

theorem light_speed_within_error_bar : (pm 2.7e-6 6.5e-6).mem (0 : ℝ) := by
  constructor <;> norm_num [pm]

theorem first_claim_outside_error_bar : dv < 2.5e-5 := by
  have h : dv ≤ (2.7e-6 + 6.5e-6 : ℝ) := dv_bar.2
  norm_num at h ⊢
  linarith

end

end WikiPhysics.RelativityEvent
