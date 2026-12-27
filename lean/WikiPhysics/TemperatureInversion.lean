import WikiPhysics.Basic

/-!
# Temperature inversion (היפוך טמפרטורה)

* Dry adiabatic lapse rate from `c_p dT = dp/ρ` and `dp = −ρ g dz`: `dT/dz = −g/c_p`; 9.76 K/km.
* Buoyancy frequency: the acceleration of a displaced parcel is `−N² z`; numbers for the standard
  atmosphere and for an inversion of 5 K per 100 m, and their ratio.
* Height reached by a warm parcel; the depth of a nocturnal inversion; subsidence heating and the
  invariant `(Γ + dT/dz)/p`; the box model.
* Ray curvature: the gradient 0.12 K/m that bends light along the Earth; sound rays.

**No experimental axiom**: an inversion has no universal measured value; the profiles in the article
are illustrative inputs, and `g`, `c_p`, the refractivity constant 77.6 are handbook values used as
plain numbers. What is checked is the algebra and the arithmetic.
-/

namespace WikiPhysics.TemperatureInversion

open Real

noncomputable section

/-- first law and hydrostatic balance along `dz` -/
theorem adiabatic (cp ρ g dT dp dz : ℝ) (hc : cp ≠ 0) (hρ : ρ ≠ 0)
    (h1 : cp * dT = dp / ρ) (h2 : dp = -ρ * g * dz) : dT = -(g / cp) * dz := by
  rw [h2] at h1
  have h3 : cp * dT = -(g * dz) := by rw [h1]; field_simp
  field_simp; linarith

theorem lapse : |(9.81 : ℝ) / 1005 - 0.00976| < 0.00001 := by rw [abs_lt]; constructor <;> norm_num

/-- acceleration of the parcel: `T_env = T + a z`, `T_parcel = T − Γ z` (denominator taken as `T`) -/
theorem parcel (g T a Γ z : ℝ) :
    g * ((T - Γ * z) - (T + a * z)) / T = -(g / T * (a + Γ)) * z := by ring

def N2 (T a : ℝ) : ℝ := 9.81 / T * (a + 0.00976)
theorem N2_standard : |N2 288 (-0.0065) - 1.11e-4| < 0.01e-4 := by
  unfold N2; rw [abs_lt]; constructor <;> norm_num
theorem N2_inversion : |N2 280 0.05 - 2.09e-3| < 0.01e-3 := by
  unfold N2; rw [abs_lt]; constructor <;> norm_num
theorem N2_ratio : 18.8 < N2 280 0.05 / N2 288 (-0.0065) ∧ N2 280 0.05 / N2 288 (-0.0065) < 18.9 := by
  unfold N2; constructor <;> norm_num

/-- period `2π/N` of the inversion: 137 s, stated as `(137)² N² ≈ (2π)²` -/
theorem period_inversion : (2 * π) ^ 2 < 138 ^ 2 * N2 280 0.05 ∧ 137 ^ 2 * N2 280 0.05 < (2 * π) ^ 2 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  unfold N2
  constructor <;> norm_num <;> nlinarith

theorem rise_normal : |(3 : ℝ) / (-0.0065 + 0.00976) - 920| < 1 := by rw [abs_lt]; constructor <;> norm_num
theorem rise_inversion : |(3 : ℝ) / (0.05 + 0.00976) - 50.2| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

theorem nocturnal : (60 : ℝ) * 36000 / 3 = 0.72e6 ∧
    |(0.72e6 : ℝ) / (1 / 2 * 1.2 * 1005 * 10) - 119| < 1 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num
theorem subsidence_heating : (2.5 : ℝ) * 9.76 = 24.4 := by norm_num
/-- a layer sinking from 500 to 850 hPa becomes isothermal within 0.05 K/km -/
theorem subsidence_layer : |((9.76 : ℝ) - 4) * (850 / 500) - 9.76| < 0.05 := by
  rw [abs_lt]; constructor <;> norm_num

theorem box_model : (1 : ℝ) * 36000 / 1500 = 24 ∧ (1 : ℝ) * 36000 / 100 = 360 ∧ (360 : ℝ) / 24 = 15 := by
  norm_num

/-! ## Rays -/

theorem light_gradient : |((1.57e-7 : ℝ) - 0.34e-7) / 1.00e-6 - 0.123| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem refractivity_slope : |(77.6e-6 : ℝ) * 1013 / 280 ^ 2 - 1.00e-6| < 0.01e-6 := by
  rw [abs_lt]; constructor <;> norm_num
theorem earth_curvature : |(1 : ℝ) / 6371000 - 1.57e-7| < 0.001e-7 := by rw [abs_lt]; constructor <;> norm_num
theorem sound_gradient : |(335.5 : ℝ) / (2 * 280) * 0.05 - 0.030| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num
/-- a ray with `R ϑ²/2 = h` lands at `2Rϑ`, and `(2Rϑ)² = 8 R h` -/
theorem sound_landing (R ϑ h : ℝ) (hh : R * ϑ ^ 2 / 2 = h) : (2 * R * ϑ) ^ 2 = 8 * R * h := by
  rw [← hh]; ring
theorem sound_range : (2.9e3 : ℝ) ^ 2 < 8 * 11200 * 100 ∧ (8 : ℝ) * 11200 * 100 < (3.0e3) ^ 2 := by
  constructor <;> norm_num

end

end WikiPhysics.TemperatureInversion
