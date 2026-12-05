import WikiPhysics.Basic

/-!
# Luminous flux (שטף הארה)

* The frequency 540 THz of the candela definition is green light of 555.2 nm.
* A 15 mW, 532 nm laser (V ≈ 0.88): about 9.0 lm.
* The Sun: 3.828×10²⁶ W × 93 lm/W ≈ 3.6×10²⁸ lm.
* Isotropic source of 1 cd: 4π ≈ 12.57 lm; Lambertian source: Φ = π I₀.
* Integrating sphere: the multiple-reflection series ρ + ρ² + … = ρ/(1−ρ).
* Efficacy of a lamp: 100 W, 1750 lm → 17.5 lm/W, 2.6 % of the 683 lm/W maximum.
-/

namespace WikiPhysics.LuminousFlux

open Real

/-- λ = c / 540 THz lies between 555.1 and 555.2 nm. -/
theorem candela_wavelength : 555.1e-9 < c / 540e12 ∧ c / 540e12 < 555.2e-9 := by
  unfold c; constructor <;> norm_num

/-- 15 mW at 532 nm, V(532) ≈ 0.88: 683 · 0.88 · 0.015 lm. -/
theorem laser_lumens : 9.0 < (683 : ℝ) * 0.88 * 0.015 ∧ (683 : ℝ) * 0.88 * 0.015 < 9.1 := by
  constructor <;> norm_num

/-- The value 8.4 lm would require V = 8.4/(683·0.015) < 0.83, i.e. about 528 nm, not 532 nm. -/
theorem table_value_needs : (8.4 : ℝ) / (683 * 0.015) < 0.83 := by norm_num

/-- The Sun: L☉ = 3.828×10²⁶ W at about 93 lm/W. -/
theorem sun_lumens : 3.5e28 < (3.828e26 : ℝ) * 93 ∧ (3.828e26 : ℝ) * 93 < 3.6e28 := by
  constructor <;> norm_num

/-- An isotropic 1 cd source emits 4π lm. -/
theorem isotropic : 12.56 < 4 * π ∧ 4 * π < 12.58 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> linarith

/-- Lambertian emitter: Φ = ∫ I₀ cos θ dΩ = 2π I₀ · ½ = π I₀. -/
theorem lambertian_flux (I₀ : ℝ) : 2 * π * I₀ * (1 / 2) = π * I₀ := by ring

/-- Integrating sphere: total of all diffuse bounces. -/
theorem sphere_series (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑' n : ℕ, ρ ^ (n + 1) = ρ / (1 - ρ) := by
  have := tsum_geometric_of_lt_one h0 h1
  rw [show (fun n : ℕ => ρ ^ (n + 1)) = fun n => ρ * ρ ^ n by funext n; ring]
  rw [tsum_mul_left, this]
  field_simp

theorem sphere_gain_098 : (0.98 : ℝ) / (1 - 0.98) = 49 := by norm_num

/-- 100 W incandescent, 1750 lm: 17.5 lm/W, about 2.6 % of the 683 lm/W limit. -/
theorem incandescent_efficacy : (1750 : ℝ) / 100 = 17.5 ∧ (17.5 : ℝ) / 683 < 0.026 := by
  constructor <;> norm_num

end WikiPhysics.LuminousFlux
