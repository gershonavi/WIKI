import WikiPhysics.Basic

/-!
# Gravitational microlensing

Checks for the Hebrew article "מיקרו-עידוש כבידתי":

* lens equation `u = x − 1/x` (angles in units of θ_E): the images `x± = (u ± √(u² + 4))/2`
  solve it, with `x₊ x₋ = −1` and `x₊ + x₋ = u`;
* total magnification `A = (u² + 2)/(u√(u² + 4))` exceeds 1: `A² − 1 = 4/(u²(u² + 4))`;
  at `u = 1`, `A = 3/√5` between 1.341 and 1.342;
* Einstein angle for 60 Jupiter masses, `d_L = 4 kpc`, `d_S = 8 kpc`:
  `θ_E² = 4 G M (d_S − d_L)/(c² d_S d_L)` between (1.16 nrad)² and (1.18 nrad)², i.e.
  0.00024 arcsec; 1 au at 4 kpc subtends 0.00025″;
* the solar gravitational focus `R☉² c²/(4GM☉)` is 545–550 au;
* the bulge optical depth 2.43 × 10⁻⁶ is about 1 in 411 000.
-/

namespace WikiPhysics.Microlensing

open WikiPhysics

/-- `x = (u + s)/2` with `s² = u² + 4` solves `x² − u x − 1 = 0`, i.e. `u = x − 1/x`. -/
theorem image_plus (u s : ℝ) (hs : s ^ 2 = u ^ 2 + 4) :
    ((u + s) / 2) ^ 2 - u * ((u + s) / 2) - 1 = 0 := by
  linear_combination hs / 4

theorem image_minus (u s : ℝ) (hs : s ^ 2 = u ^ 2 + 4) :
    ((u - s) / 2) ^ 2 - u * ((u - s) / 2) - 1 = 0 := by
  linear_combination hs / 4

theorem images_product (u s : ℝ) (hs : s ^ 2 = u ^ 2 + 4) : ((u + s) / 2) * ((u - s) / 2) = -1 := by
  linear_combination -hs / 4

/-- `A² − 1 = 4/(u²(u²+4))` for `A = (u²+2)/(u s)`, `s² = u²+4`. -/
theorem magnification_gt_one (u s : ℝ) (hu : u ≠ 0) (hs : s ^ 2 = u ^ 2 + 4) (hs0 : s ≠ 0) :
    ((u ^ 2 + 2) / (u * s)) ^ 2 - 1 = 4 / (u ^ 2 * (u ^ 2 + 4)) := by
  have h4 : u ^ 2 + 4 ≠ 0 := by positivity
  rw [div_pow, mul_pow, hs]
  field_simp <;> ring

/-- `A(1) = 3/√5` lies between 1.341 and 1.342. -/
theorem A_at_one : 1.341 < 3 / Real.sqrt 5 ∧ 3 / Real.sqrt 5 < 1.342 := by
  have s1 : (2.2360 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < Real.sqrt 5 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- `θ_E²` (rad²) for `GM = 60 × 1.26686534 × 10¹⁷`, `d_L = 4000 pc`, `d_S = 8000 pc`,
`1 pc = 3.0857 × 10¹⁶ m`. -/
theorem einstein_angle :
    (1.16e-9 : ℝ) ^ 2 < 4 * (60 * 1.26686534e17) / c ^ 2 * (4000 * 3.0857e16) / (8000 * 3.0857e16 * (4000 * 3.0857e16)) ∧
    4 * (60 * 1.26686534e17) / c ^ 2 * (4000 * 3.0857e16) / (8000 * 3.0857e16 * (4000 * 3.0857e16)) < (1.18e-9 : ℝ) ^ 2 := by
  unfold c; norm_num

/-- In arcseconds (`206 264.8″` per radian): between 0.000239 and 0.000244. -/
theorem einstein_arcsec : (0.000239 : ℝ) < 1.16e-9 * 206264.8 ∧ (1.18e-9 : ℝ) * 206264.8 < 0.000244 := by
  norm_num

/-- Solar gravitational focus in astronomical units (1 au = 1.495978707 × 10¹¹ m). -/
theorem solar_focus : (545 : ℝ) < (6.957e8) ^ 2 * c ^ 2 / (4 * 1.32712440018e20) / 1.495978707e11 ∧
    (6.957e8 : ℝ) ^ 2 * c ^ 2 / (4 * 1.32712440018e20) / 1.495978707e11 < 550 := by
  unfold c; norm_num

theorem optical_depth : (411000 : ℝ) < 1 / 2.43e-6 ∧ (1 : ℝ) / 2.43e-6 < 412000 := by norm_num

end WikiPhysics.Microlensing
