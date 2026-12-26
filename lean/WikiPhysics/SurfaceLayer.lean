import Mathlib

/-!
# Atmospheric surface layer

No experimental axiom (κ = 0.4 is the von Kármán constant, used as a parameter).
Checked: the log profile `u = (u*/κ) ln(z/z0)` has shear `u*/(κ z)`; the wind ratio
between 10 m and 1 m for z0 = 0.1 m is exactly 2; surface stress ρu*²; and the
Obukhov length of the example.
-/

namespace WikiPhysics.SurfaceLayer

open Real

theorem log_shear (us κ z0 z : ℝ) (hz : 0 < z) (hz0 : 0 < z0) :
    HasDerivAt (fun z => us / κ * Real.log (z / z0)) (us / (κ * z)) z := by
  have h1 : HasDerivAt (fun z : ℝ => z / z0) (1 / z0) z := by
    simpa using (hasDerivAt_id z).div_const z0
  have h2 := (h1.log (by positivity)).const_mul (us / κ)
  convert h2 using 1
  have : z / z0 ≠ 0 := by positivity
  field_simp

/-- With z0 = 0.1 m: `ln(10/0.1) / ln(1/0.1) = ln 100 / ln 10 = 2`. -/
theorem ratio_10_1 : Real.log (10 / (1/10)) / Real.log (1 / (1/10)) = 2 := by
  rw [show (10:ℝ) / (1/10) = 10 ^ 2 by norm_num, show (1:ℝ) / (1/10) = 10 by norm_num, Real.log_pow]
  have : Real.log 10 ≠ 0 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 10); linarith
  field_simp
  norm_num

/-- Surface stress `ρ u*²` = 1.2 · 0.4² = 0.192 Pa. -/
theorem stress : (1.2:ℝ) * 0.4 ^ 2 = 0.192 := by norm_num

/-- Obukhov length `L = -u*³ θ / (κ g F)` with u* = 0.3, θ = 300 K, F = 0.1 K m/s, κ = 0.4,
g = 9.81: `L = -(81/10)/(3924/10000) = -20250/981 ∈ (-20.7, -20.6)` m. -/
theorem obukhov : -(((3:ℝ)/10) ^ 3 * 300) / (4/10 * (981/100) * (1/10)) = -(20250 / 981) ∧
    (-207/10 : ℝ) < -(20250 / 981) ∧ -(20250 / 981 : ℝ) < -206/10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_div]; congr 1; norm_num
  · norm_num
  · norm_num

end WikiPhysics.SurfaceLayer
