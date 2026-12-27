import WikiPhysics.Basic

/-!
# Absolute zero — האפס המוחלט

* Historical axiom: gas-thermometer determinations of absolute zero from the early 20th century ranged from
  −274.5 to −271.1 °C (this is a published range of values, not a standard error).
  `exact_within_error_bar`: the value fixed today by definition, −273.15 °C, lies in the range.
  `gay_lussac_outside_error_bar`: Gay-Lussac's coefficient 0.00375 (1802) gives a value outside it.
* `extrapolate`: the line P₀(1 + αt) vanishes exactly at t = −1/α.
* `cooling_work`: Carnot: the minimum work is Q(Th − Tc)/Tc; `work_77`, `work_4`, `work_mK`: table values.
* `never_reached`: T₀/rⁿ > 0 for every n. `six_steps`: 300 K / 10⁶ < 1 mK ≤ 300 K / 10⁵.
* `zero_point`: σx σp ≥ ħ/2 implies σp²/2m + ½mω²σx² ≥ ½ħω.
* `negative_temperature`: exchanging the populations changes the sign of ln((1−x)/x).
* Not proved: the third law itself (a physical postulate), Debye's formula, the condensation temperature.
-/

namespace WikiPhysics.AbsoluteZeroArticle

noncomputable section

axiom tEarly : ℝ
axiom tEarly_bar : (-274.5 : ℝ) ≤ tEarly ∧ tEarly ≤ (-271.1 : ℝ)

theorem exact_within_error_bar : (-274.5 : ℝ) ≤ -273.15 ∧ (-273.15 : ℝ) ≤ -271.1 := by
  constructor <;> norm_num

theorem gay_lussac_outside_error_bar : (-271.1 : ℝ) < -(1 / 0.00375) := by norm_num

theorem extrapolate (P0 a t : ℝ) (hP : P0 ≠ 0) (ha : a ≠ 0) :
    P0 * (1 + a * t) = 0 ↔ t = -(1 / a) := by
  constructor
  · intro h
    have h1 : 1 + a * t = 0 := (mul_eq_zero.mp h).resolve_left hP
    have h2 : a * t = -1 := by linarith
    field_simp
    linarith
  · intro h
    have h3 : a * (1 / a) = 1 := mul_one_div_cancel ha
    rw [h, mul_neg, h3]; ring

theorem fahrenheit : (-273.15 : ℝ) * 1.8 + 32 = -459.67 := by norm_num

theorem cooling_work (Qc Qh Tc Th : ℝ) (hc : Tc ≠ 0) (h : Qh = Qc * (Th / Tc)) :
    Qh - Qc = Qc * ((Th - Tc) / Tc) := by
  rw [h, sub_div, div_self hc]; ring

theorem work_77 : (2.89 : ℝ) < (300 - 77) / 77 ∧ (300 - 77) / 77 < (2.9 : ℝ) := by
  constructor <;> norm_num

theorem work_4 : (70 : ℝ) < (300 - 4.2) / 4.2 ∧ (300 - 4.2) / 4.2 < (71 : ℝ) := by
  constructor <;> norm_num

theorem work_mK : ((300 : ℝ) - 0.001) / 0.001 = 299999 := by norm_num

theorem never_reached (T0 r : ℝ) (h0 : 0 < T0) (hr : 0 < r) (n : ℕ) : 0 < T0 / r ^ n := by positivity

theorem six_steps : (300 : ℝ) / 10 ^ 6 < 0.001 ∧ (0.001 : ℝ) < 300 / 10 ^ 5 := by
  constructor <;> norm_num

theorem zero_point (m w hb x p : ℝ) (hm : 0 < m) (hw : 0 < w) (h : hb / 2 ≤ x * p) :
    hb * w / 2 ≤ p ^ 2 / (2 * m) + 1 / 2 * m * w ^ 2 * x ^ 2 := by
  have e1 : p ^ 2 / (2 * m) + 1 / 2 * m * w ^ 2 * x ^ 2 - w * (x * p) = (p - m * w * x) ^ 2 / (2 * m) := by
    first | (field_simp; ring) | field_simp
  have e2 : 0 ≤ (p - m * w * x) ^ 2 / (2 * m) := by positivity
  have e3 : w * (hb / 2) ≤ w * (x * p) := mul_le_mul_of_nonneg_left h hw.le
  linarith

theorem negative_temperature (x : ℝ) :
    Real.log ((1 - (1 - x)) / (1 - x)) = -Real.log ((1 - x) / x) := by
  rw [← Real.log_inv, inv_div]; congr 1; ring

theorem ratio_20_10 : (1.035 : ℝ) < 293.15 / 283.15 ∧ 293.15 / 283.15 < (1.036 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.AbsoluteZeroArticle
