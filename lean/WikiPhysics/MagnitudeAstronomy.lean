import WikiPhysics.Basic

/-!
# Magnitude (astronomy) (בהירות (אסטרונומיה))

* Pogson's ratio: five magnitudes are exactly a factor 100; one magnitude is 100^(1/5),
  between 2.511 and 2.513.
* Distance modulus: 2.5·log₁₀((d/10)²) = 5(log₁₀ d − 1).
* Decibels: 10·log₁₀(10^(−0.4 Δm)) = −4 Δm.
* Betelgeuse (M_V = −5.85) versus α Cen A (M_V = 4.38): luminosity ratio 10^(0.4·10.23) > 12 000.
* The table entry for magnitude 35 relative to magnitude 0 is 10⁻¹⁴ exactly (not 9.97×10⁻¹⁵).
-/

namespace WikiPhysics.MagnitudeAstronomy

open Real

theorem five_magnitudes : (10 : ℝ) ^ ((0.4 : ℝ) * 5) = 100 := by norm_num

/-- 100^(1/5) between 2.511 and 2.513. -/
theorem pogson_ratio : 2.511 < (100 : ℝ) ^ ((1 : ℝ) / 5) ∧ (100 : ℝ) ^ ((1 : ℝ) / 5) < 2.513 := by
  have h5 : ((100 : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = 100 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hpos : 0 < (100 : ℝ) ^ ((1 : ℝ) / 5) := by positivity
  constructor
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hpos.le hc 5
    rw [h5] at this; norm_num at this
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 5
    rw [h5] at this; norm_num at this

/-- Distance modulus. -/
theorem distance_modulus (d : ℝ) (hd : 0 < d) :
    2.5 * logb 10 ((d / 10) ^ 2) = 5 * (logb 10 d - 1) := by
  rw [Real.logb_pow, Real.logb_div hd.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
  push_cast; ring

/-- Level in decibels of a magnitude difference. -/
theorem decibels (Δm : ℝ) : 10 * logb 10 ((10 : ℝ) ^ (-0.4 * Δm)) = -4 * Δm := by
  rw [Real.logb_rpow (by norm_num) (by norm_num)]; ring

/-- Luminosity ratio Betelgeuse / α Cen A in V: 10^(0.4·10.23) = 10^4.092 > 12 000. -/
theorem betelgeuse_ratio : (12000 : ℝ) < (10 : ℝ) ^ ((0.4 : ℝ) * (4.38 - (-5.85))) := by
  have h : (0.4 : ℝ) * (4.38 - (-5.85)) = 4 + 0.092 := by norm_num
  rw [h, Real.rpow_add (by norm_num)]
  have h4 : (10 : ℝ) ^ (4 : ℝ) = 10000 := by norm_num
  rw [h4]
  -- 10^0.092 > 1.2 because 1.2^(1/0.092) < 10, i.e. 1.2^25 < 10^2.3; use 1.2^25 < 100 < 10^2.3
  have hlo : (1.2 : ℝ) < (10 : ℝ) ^ (0.092 : ℝ) := by
    have h25 : ((10 : ℝ) ^ (0.092 : ℝ)) ^ (25 : ℕ) = (10 : ℝ) ^ (2.3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h23 : (100 : ℝ) < (10 : ℝ) ^ (2.3 : ℝ) := by
      have : (10 : ℝ) ^ (2 : ℝ) < (10 : ℝ) ^ (2.3 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by positivity) hc 25
    rw [h25] at this
    norm_num at this; linarith
  nlinarith

theorem table_35 : (10 : ℝ) ^ ((-0.4 : ℝ) * 35) = 1e-14 := by
  rw [show (-0.4 : ℝ) * 35 = -(14 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]; norm_num

end WikiPhysics.MagnitudeAstronomy
