import WikiPhysics.Basic

/-!
# אור יום — day length and illuminance

* Sunrise hour angle `H₀`: `cos H₀ = −tan φ tan δ` (geometric centre on the horizon). At the
  equinox (`δ = 0`) `cos H₀ = 0`, `H₀ = π/2`, and the day lasts `24·(2H₀)/(2π) = 12` h everywhere.
* With refraction and the Sun's radius (−0.833°) the equatorial equinox day is
  `24·2·90.833/360 ≈ 12.11` h ≈ 12 h 7 min.
* No sunset (polar day) when `tan φ tan δ > 1`: then `−tan φ tan δ < −1` has no `cos H₀`.
* Luminous efficacy of AM1.5 sunlight: `109 880 lx / 1000.4 W m⁻² ≈ 109.8 lm/W`.
* Brightest sunlight is about half a million times brighter than a full Moon (120 000 / 0.25).
-/

namespace WikiPhysics.Daylight
open WikiPhysics

/-- Day length (hours) from the hour angle `H₀` (radians). -/
noncomputable def dayLength (H₀ : ℝ) : ℝ := 24 * (2 * H₀) / (2 * Real.pi)

theorem equinox : dayLength (Real.arccos 0) = 12 := by
  unfold dayLength
  rw [Real.arccos_zero]
  have := Real.pi_pos.ne'
  field_simp <;> ring

/-- Equinox day at the equator with refraction (−0.833°): about 12.11 h. -/
theorem equator_refraction : (12.11 : ℝ) < 24 * 2 * 90.833 / 360 ∧ (24 * 2 * 90.833 / 360 : ℝ) < 12.12 := by
  constructor <;> norm_num

/-- Polar day: if `tan φ tan δ > 1` there is no hour angle with `cos H₀ = −tan φ tan δ`. -/
theorem polar_day (t : ℝ) (ht : 1 < t) (H : ℝ) : Real.cos H ≠ -t := by
  intro h
  have := Real.neg_one_le_cos H
  linarith

/-- Luminous efficacy of the AM1.5 reference spectrum (lm/W). -/
theorem efficacy : (109.8 : ℝ) < 109880 / 1000.4 ∧ (109880 / 1000.4 : ℝ) < 109.9 := by
  constructor <;> norm_num

/-- Sun versus full Moon. -/
theorem sun_moon : (120000 : ℝ) / 0.25 = 480000 := by norm_num

end WikiPhysics.Daylight
