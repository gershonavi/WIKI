import WikiPhysics.Basic

/-!
# Luminous intensity (עוצמת הארה)

* A 1 cd isotropic source at 555 nm radiates 4π/683 W ≈ 18.40 mW.
* Inverse-square and cosine law: E = I cos θ / r²; on a flat floor E ∝ cos³ θ.
* A uniform Lambertian disc of radius a: E = π L a²/(r² + a²); the point-source law
  overestimates by a²/r², which is 1 % at r = 5 D (the "five-times rule").
* A candle: about 1 cd, 12.6 lm for about 80 W of heat — 0.16 lm/W.
-/

namespace WikiPhysics.LuminousIntensity

open Real

theorem one_candela_power : 0.01839 < 4 * π / 683 ∧ 4 * π / 683 < 0.01841 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Illuminance from a point source. -/
noncomputable def illum (I r θ : ℝ) : ℝ := I * cos θ / r ^ 2

/-- Doubling the distance quarters the illuminance. -/
theorem inverse_square (I r θ : ℝ) (hr : r ≠ 0) : illum I (2 * r) θ = illum I r θ / 4 := by
  unfold illum; field_simp; ring

/-- Lamp at height h above a floor: at horizontal offset d, r = h / cos θ, so
E = I cos³θ / h². -/
theorem floor_cos_cube (I h θ : ℝ) (hc : cos θ ≠ 0) (hh : h ≠ 0) :
    illum I (h / cos θ) θ = I * cos θ ^ 3 / h ^ 2 := by
  unfold illum; field_simp

/-- 100 cd at 2 m, normal incidence: 25 lx. -/
theorem example_25lx : illum 100 2 0 = 25 := by
  unfold illum; simp; norm_num

/-- Disc versus point: the ratio of the exact to the point-source value. -/
theorem disc_ratio (a r : ℝ) (hr : 0 < r) :
    (π * a ^ 2 / (r ^ 2 + a ^ 2)) / (π * a ^ 2 / r ^ 2) = r ^ 2 / (r ^ 2 + a ^ 2) ∨ a = 0 := by
  by_cases ha : a = 0
  · exact Or.inr ha
  · left
    have hπ := Real.pi_pos
    have h1 : r ^ 2 + a ^ 2 ≠ 0 := by positivity
    field_simp

/-- Five-times rule: r = 5 D = 10 a gives a point-source overestimate of exactly 1 %. -/
theorem five_times_rule (a : ℝ) (ha : a ≠ 0) :
    (π * a ^ 2 / (10 * a) ^ 2) / (π * a ^ 2 / ((10 * a) ^ 2 + a ^ 2)) = 1.01 := by
  have hπ := Real.pi_pos
  field_simp
  ring

/-- Candle: 4π lm from about 80 W. -/
theorem candle_efficacy : 4 * π / 80 < 0.16 := by
  have := Real.pi_lt_d2
  rw [div_lt_iff₀ (by norm_num)]; linarith

end WikiPhysics.LuminousIntensity
