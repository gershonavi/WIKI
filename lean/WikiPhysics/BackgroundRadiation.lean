import WikiPhysics.Basic

/-!
# קרינת רקע מייננת (Background radiation)

Arithmetic in the dose table (mSv per year, UNSCEAR 2008 / NCRP / Japan) and simple decay
estimates.
-/

namespace WikiPhysics.BackgroundRadiation

/-- World, natural: radon 1.26 + food 0.29 + ground 0.48 + cosmic 0.39 = 2.42
(the table rounds this to 2.40). -/
theorem world_natural : (1.26 : ℝ) + 0.29 + 0.48 + 0.39 = 2.42 := by norm_num

/-- World, artificial: 0.60 + 0.005 + 0.005 + 0.002 + 0.0002 = 0.6122 ≈ 0.61. -/
theorem world_artificial : (0.60 : ℝ) + 0.005 + 0.005 + 0.002 + 0.0002 = 0.6122 := by norm_num

/-- World total with the table's rounded subtotals: 2.40 + 0.61 = 3.01. -/
theorem world_total : (2.40 : ℝ) + 0.61 = 3.01 := by norm_num

theorem us_natural : (2.28 : ℝ) + 0.28 + 0.21 + 0.33 = 3.10 := by norm_num
theorem us_artificial : (3.00 : ℝ) + 0.13 + 0.005 + 0.003 = 3.138 := by norm_num
theorem us_total : (3.10 : ℝ) + 3.14 = 6.24 := by norm_num

theorem japan_natural : (0.40 : ℝ) + 0.40 + 0.40 + 0.30 = 1.50 := by norm_num
theorem japan_artificial : (2.30 : ℝ) + 0.01 + 0.01 + 0.01 + 0.001 = 2.331 := by norm_num
theorem japan_total : (1.50 : ℝ) + 2.33 = 3.83 := by norm_num

/-- Natural dose is about four times the artificial dose worldwide. -/
theorem natural_about_four_times : 3.9 < (2.4 : ℝ) / 0.6122 ∧ (2.4 : ℝ) / 0.6122 < 4 := by
  constructor <;> norm_num

/-- Internal dose without radon: 0.17 (K-40) + 0.12 (U, Th) + 0.012 (C-14) ≈ 0.3. -/
theorem internal : (0.17 : ℝ) + 0.12 + 0.012 = 0.302 := by norm_num

/-- U-238: age of the Earth ≈ one half-life (4.5 Gyr), so half remains. -/
theorem uranium_half : (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 := by norm_num

/-- K-40: 4.5 Gyr / 1.25 Gyr = 3.6 half-lives; the remaining fraction x = 2^(−3.6) satisfies
x⁵ = 2⁻¹⁸, and 0.08⁵ < 2⁻¹⁸ < 0.09⁵, so about 8 % remains. -/
theorem potassium_fraction :
    (0.08 : ℝ) ^ 5 < (2 : ℝ)⁻¹ ^ 18 ∧ (2 : ℝ)⁻¹ ^ 18 < (0.09 : ℝ) ^ 5 := by
  constructor <;> norm_num

/-- Monazite beach: 90 μGy/h × 8766 h/yr ≈ 0.79 Gy per year. -/
theorem monazite : (90e-6 : ℝ) * 8766 = 0.78894 := by norm_num

end WikiPhysics.BackgroundRadiation
