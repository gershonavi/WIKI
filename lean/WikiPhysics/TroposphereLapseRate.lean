import Mathlib

/-!
# Troposphere — טרופוספירה

* `dry_lapse`: c_p dT = v dp, dp = −ρ g dz and vρ = 1 give dT = −(g/c_p) dz.
* `dry_lapse_value`: 9.81/1005 is between 9.7 and 9.8 K/km.
* `exponent`: gM/(RΓ) between 5.25 and 5.26.
* `pressure_11km_within_error_bar`: the exponent lies between 5 and 6, so the pressure ratio must lie between the
  sixth and the fifth power of the temperature ratio; the tabulated value (axiom: 0.2234, standard-atmosphere table, OUR bar ±0.0005) does. This is a coarse check; the value 0.223 itself was
  computed numerically.
* `parcel`, `mass_below`, `column`: the remaining numbers.
-/

namespace WikiPhysics.TroposphereLapseRate

noncomputable section

theorem dry_lapse (cp dT v dp ρ g dz : ℝ) (hc : cp ≠ 0) (h1 : cp * dT = v * dp) (h2 : dp = -ρ * g * dz)
    (h3 : v * ρ = 1) : dT = -(g / cp) * dz := by
  have h4 : cp * dT = -(g * dz) := by
    rw [h1, h2]
    linear_combination (-(g * dz)) * h3
  have h5 : cp * dT = cp * (-(g / cp) * dz) := by
    rw [h4]
    have h6 : cp * (g / cp) = g := mul_div_cancel₀ g hc
    linear_combination dz * h6
  exact mul_left_cancel₀ hc h5

theorem dry_lapse_value : (9.7 : ℝ) < 9.81 / 1005 * 1000 ∧ (9.81 : ℝ) / 1005 * 1000 < 9.8 := by norm_num

theorem exponent : (5.25 : ℝ) < 9.80665 * 0.0289644 / (8.314462 * 0.0065) ∧
    (9.80665 : ℝ) * 0.0289644 / (8.314462 * 0.0065) < 5.26 := by norm_num

/-- tabulated p/p₀ at 11 km -/
axiom ratio11 : ℝ
axiom ratio11_bar : |ratio11 - 0.2234| ≤ 0.0005

theorem pressure_11km_within_error_bar :
    (1 - 71.5 / 288.15) ^ 6 < ratio11 ∧ ratio11 < (1 - 71.5 / 288.15) ^ 5 := by
  have h := abs_le.mp ratio11_bar
  have h1 : (1 - 71.5 / 288.15 : ℝ) ^ 6 < 0.19 := by norm_num
  have h2 : (0.24 : ℝ) < (1 - 71.5 / 288.15) ^ 5 := by norm_num
  constructor <;> linarith [h.1, h.2]

theorem mass_below : 0.77 < 1 - ratio11 ∧ 1 - ratio11 < 0.78 := by
  have h := abs_le.mp ratio11_bar
  constructor <;> linarith [h.1, h.2]

theorem parcel : |(25 : ℝ) - 9.8 * 1.04 - 5 * (4 - 1.04)| < 0.1 ∧ |(25 : ℝ) - 9.8 * 4 + 14.2| < 0.1 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num

theorem column : (10300 : ℝ) < 101325 / 9.80665 ∧ (101325 : ℝ) / 9.80665 < 10340 := by norm_num

end

end WikiPhysics.TroposphereLapseRate
