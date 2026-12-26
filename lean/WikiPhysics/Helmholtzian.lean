import Mathlib

/-!
# The Helmholtzian `H = ∂ω/∂t − ∇×(v×ω)`

No experimental axiom. Checked: viscous core growth of a Lamb–Oseen vortex
(r_c = √(4νt)), and Bjerknes' circulation-theorem estimate for a sea breeze
(`dΓ/dt = R ln(p1/p2) ΔT`, with log bounds from `1 - 1/x ≤ ln x ≤ x - 1`).
-/

namespace WikiPhysics.Helmholtzian

open Real

/-- Lamb–Oseen core radius after 100 s in water (ν = 10⁻⁶ m²/s): √(4·10⁻⁶·100) = 0.02 m. -/
theorem core_radius : Real.sqrt (4 * (1 / 1000000) * 100) = 2 / 100 := by
  rw [show (4:ℝ) * (1 / 1000000) * 100 = (2 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Core area grows linearly in time: `π (√(4νt))² = 4π ν t`. -/
theorem core_area (ν t : ℝ) (h : 0 ≤ ν * t) : π * Real.sqrt (4 * ν * t) ^ 2 = 4 * π * ν * t := by
  rw [Real.sq_sqrt (by nlinarith)]; ring

/-- `ln(10/9)` lies between `1/10` and `1/9`. -/
theorem log_bounds : (1 / 10 : ℝ) ≤ Real.log (10 / 9) ∧ Real.log (10 / 9) ≤ 1 / 9 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9 / 10)
    have h2 : Real.log (9 / 10) = -Real.log (10 / 9) := by
      rw [show (9 / 10 : ℝ) = (10 / 9)⁻¹ by norm_num, Real.log_inv]
    rw [h2] at h; linarith
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10 / 9)
    linarith

/-- Sea breeze (Bjerknes): `dΓ/dt = R ln(p1/p2) ΔT` with R = 287, p1/p2 = 10/9, ΔT = 10 K
lies between 287 and 319 m²/s². -/
theorem bjerknes : (287:ℝ) ≤ 287 * Real.log (10 / 9) * 10 ∧ 287 * Real.log (10 / 9) * 10 ≤ 319 := by
  obtain ⟨h1, h2⟩ := log_bounds
  constructor <;> nlinarith

/-- Mean tangential acceleration on a 42 km loop: between 287/42000 and 319/42000 ≈ 7 mm/s². -/
theorem breeze_accel (G : ℝ) (h1 : 287 ≤ G) (h2 : G ≤ 319) :
    (6.8e-3:ℝ) < G / 42000 ∧ G / 42000 < 7.6e-3 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end WikiPhysics.Helmholtzian
