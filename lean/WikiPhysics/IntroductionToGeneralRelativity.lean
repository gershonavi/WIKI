import WikiPhysics.Basic

/-!
# Introduction to general relativity — Gravity Probe B and the GPS clocks

* Experimental axioms (Everitt et al., Phys. Rev. Lett. 106, 221101, 2011), stated 1σ bars:
  geodetic precession 6601.8 ± 18.3 mas/yr and frame-dragging 37.2 ± 7.2 mas/yr.
* Within: the general-relativity predictions for the Gravity Probe B orbit,
  6606.1 mas/yr and 39.2 mas/yr.
* Excluded: no precession at all (Newton) for both effects, and a geodetic precession
  without the curvature of space (γ = 0), which would be one third of the GR value, 2202.0 mas/yr.
* Worked numbers: the GPS clock offsets (+45.7 μs/day from gravity, −7.2 μs/day from speed),
  the Pound–Rebka shift gh/c², the bending of light at the Sun's limb, the Schwarzschild
  radius of the Sun, and the distances along parallels on the Earth.
-/

namespace WikiPhysics.IntroductionToGeneralRelativity

/-- Geodetic precession of the Gravity Probe B gyroscopes, mas/yr. -/
axiom geodetic : ℝ
axiom gpb_geodetic : (pm 6601.8 18.3).mem geodetic

/-- Frame-dragging precession of the Gravity Probe B gyroscopes, mas/yr. -/
axiom frameDragging : ℝ
axiom gpb_frame_dragging : (pm 37.2 7.2).mem frameDragging

theorem geodetic_gr_within_error_bar : (pm 6601.8 18.3).mem (6606.1 : ℝ) := by
  constructor <;> norm_num

theorem frame_dragging_gr_within_error_bar : (pm 37.2 7.2).mem (39.2 : ℝ) := by
  constructor <;> norm_num

theorem geodetic_newton_excluded : ¬ (pm 6601.8 18.3).mem (0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem frame_dragging_zero_excluded : ¬ (pm 37.2 7.2).mem (0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- The geodetic rate scales as (1/2 + γ); without the curvature of space (γ = 0 instead of 1)
it would be one third of the GR value, 6606.1 / 3. -/
theorem geodetic_no_space_curvature_excluded : ¬ (pm 6601.8 18.3).mem ((6606.1 : ℝ) / 3) := by
  rintro ⟨h, _⟩; norm_num at h

/-- The measured frame dragging is at least 30 mas/yr, more than four bars above zero. -/
theorem frame_dragging_positive : 4 * 7.2 < frameDragging := by
  obtain ⟨h, _⟩ := gpb_frame_dragging
  change (37.2 : ℝ) - 7.2 ≤ frameDragging at h
  linarith

/-- GPS, gravity: GM/c² (1/R_E − 1/r) per day, between 45.6 and 45.8 μs. -/
theorem gps_gravity :
    (45.6e-6 : ℝ) < 3.986004418e14 / 299792458 ^ 2 * (1 / 6.371e6 - 1 / 2.656175e7) * 86400 ∧
    3.986004418e14 / (299792458 : ℝ) ^ 2 * (1 / 6.371e6 - 1 / 2.656175e7) * 86400 < 45.8e-6 := by
  constructor <;> norm_num

/-- GPS, speed: v²/(2c²) = GM/(2 r c²) per day, between 7.2 and 7.3 μs. -/
theorem gps_speed :
    (7.2e-6 : ℝ) < 3.986004418e14 / 2.656175e7 / (2 * 299792458 ^ 2) * 86400 ∧
    3.986004418e14 / 2.656175e7 / (2 * (299792458 : ℝ) ^ 2) * 86400 < 7.3e-6 := by
  constructor <;> norm_num

/-- Pound–Rebka: gh/c² for a 22.5 m tower is between 2.45 and 2.46 × 10⁻¹⁵. -/
theorem pound_rebka : 2.45e-15 < 9.81 * 22.5 / (299792458 : ℝ) ^ 2 ∧
    9.81 * 22.5 / (299792458 : ℝ) ^ 2 < 2.46e-15 := by
  constructor <;> norm_num

/-- Light grazing the Sun: 4GM/(c²R) is between 8.48 and 8.50 microradians (1.75″). -/
theorem light_bending : 8.48e-6 < 4 * 1.32712440018e20 / ((299792458 : ℝ) ^ 2 * 6.957e8) ∧
    4 * 1.32712440018e20 / ((299792458 : ℝ) ^ 2 * 6.957e8) < 8.50e-6 := by
  constructor <;> norm_num

/-- Schwarzschild radius of the Sun, 2GM/c², between 2953 and 2954 m. -/
theorem sun_schwarzschild : 2953 < 2 * 1.32712440018e20 / (299792458 : ℝ) ^ 2 ∧
    2 * 1.32712440018e20 / (299792458 : ℝ) ^ 2 < 2954 := by
  constructor <;> norm_num

/-- 30° of longitude on the equator is 2π·6371/12 km, between 3335 and 3336 km. -/
theorem equator_30deg : 3335 < 2 * Real.pi * 6371 / 12 ∧ 2 * Real.pi * 6371 / 12 < 3336 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> nlinarith

end WikiPhysics.IntroductionToGeneralRelativity
