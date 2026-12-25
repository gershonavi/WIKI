import WikiPhysics.Basic

/-!
# Atmospheric acoustics (אקוסטיקה אטמוספרית)

**No experimental axiom.** The article explains propagation of sound in the atmosphere
with worked examples; the file checks their arithmetic:
* ideal-gas speed of sound `c² = γRT/M` for dry air (`γ = 1.4`, `M = 0.0289647 kg/mol`) at
  0 °C: `331.3 < c < 331.4 m/s`; and `c(20 °C)²/c(0 °C)² = 293.15/273.15`;
* radius of curvature of a ray for the standard lapse rate: `dc/dz = 0.6 · 0.0065 s⁻¹`,
  `R = 343/0.0039 ≈ 87 949 m`;
* the shadow-zone distance `x = √(2R)(√h_s + √h_r)` for `h_s = h_r = 2 m`:
  `√(2R)` lies between 419 and 420 m^{1/2}, so `x` is between 1185 and 1188 m.
-/

namespace WikiPhysics.AtmosphericAcoustics

open WikiPhysics Real

theorem c0_bounds : (331.3:ℝ) ^ 2 < 1.4 * R * 273.15 / 0.0289647 ∧
    1.4 * R * 273.15 / 0.0289647 < (331.4:ℝ) ^ 2 := by
  unfold R kB NA; constructor <;> norm_num

theorem temperature_ratio (γ Rg M : ℝ) (hM : M ≠ 0) (h0 : γ * Rg ≠ 0) :
    (γ * Rg * 293.15 / M) / (γ * Rg * 273.15 / M) = 293.15 / 273.15 := by
  first
  | (field_simp; ring)
  | field_simp

theorem ray_radius : (87948:ℝ) < 343 / (0.6 * 0.0065) ∧ 343 / (0.6 * 0.0065) < (87949:ℝ) := by
  constructor <;> norm_num

theorem shadow_zone :
    (1185:ℝ) < Real.sqrt (2 * (343 / (0.6 * 0.0065))) * (2 * Real.sqrt 2) ∧
    Real.sqrt (2 * (343 / (0.6 * 0.0065))) * (2 * Real.sqrt 2) < 1188 := by
  have a1 : (419:ℝ) < Real.sqrt (2 * (343 / (0.6 * 0.0065))) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt (2 * (343 / (0.6 * 0.0065))) < (420:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b1 : (1.4142:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b2 : Real.sqrt 2 < (1.4143:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have l : (419:ℝ) * (2 * 1.4142) < Real.sqrt (2 * (343 / (0.6 * 0.0065))) * (2 * Real.sqrt 2) :=
    mul_lt_mul'' a1 (by linarith) (by norm_num) (by norm_num)
  have u : Real.sqrt (2 * (343 / (0.6 * 0.0065))) * (2 * Real.sqrt 2) < (420:ℝ) * (2 * 1.4143) :=
    mul_lt_mul'' a2 (by linarith) (Real.sqrt_nonneg _) (by positivity)
  constructor <;> nlinarith

end WikiPhysics.AtmosphericAcoustics
