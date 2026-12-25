import Mathlib

/-!
# Laser ion acceleration

No experimental axiom: model estimates of the article (ponderomotive hot-electron
temperature, sheath field, light-sail velocity) with illustrative parameters.
-/

namespace WikiPhysics.LaserIonAcceleration

/-- Normalized amplitude `a0 = 0.855 λ[μm] √(I/10^18)` at λ = 0.8 μm, I = 10^20 W/cm²:
`a0 = 0.855 · 0.8 · 10 = 6.84`. -/
theorem a0_value : (855 / 1000 : ℝ) * (8 / 10) * Real.sqrt 100 = 684 / 100 := by
  rw [show (100:ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Ponderomotive scaling `T_h = m c² (√(1 + a0²/2) - 1)`: √(1 + 6.84²/2) ∈ (4.938, 4.939),
so T_h ∈ (2.01, 2.02) MeV with m c² = 0.511 MeV. -/
theorem sqrt_bound : (4.938:ℝ) < Real.sqrt (1 + (684 / 100) ^ 2 / 2) ∧
    Real.sqrt (1 + (684 / 100) ^ 2 / 2) < 4.939 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem hot_temperature : (2.01:ℝ) < 0.511 * (Real.sqrt (1 + (684 / 100) ^ 2 / 2) - 1) ∧
    0.511 * (Real.sqrt (1 + (684 / 100) ^ 2 / 2) - 1) < 2.02 := by
  obtain ⟨h1, h2⟩ := sqrt_bound
  constructor <;> nlinarith

/-- `T_h` grows with `a0`. -/
theorem hot_temperature_mono (a b : ℝ) (h0 : 0 ≤ a) (hab : a < b) :
    Real.sqrt (1 + a ^ 2 / 2) - 1 < Real.sqrt (1 + b ^ 2 / 2) - 1 := by
  have : 1 + a ^ 2 / 2 < 1 + b ^ 2 / 2 := by nlinarith
  have := Real.sqrt_lt_sqrt (by positivity) this
  linarith

/-- Light sail (non-relativistic): `v = 2 I t / (c σ)`. With I = 10^24 W/m²,
t = 30 fs, σ = 2·10⁻⁵ kg/m² and c = 299792458 m/s, v ∈ (1.000, 1.001) × 10⁷ m/s. -/
theorem light_sail : (1.000e7:ℝ) < 2 * 1e24 * 30e-15 / (299792458 * 2e-5) ∧
    2 * 1e24 * 30e-15 / (299792458 * 2e-5) < (1.001e7:ℝ) := by
  constructor <;> norm_num

/-- Radiation pressure on a perfect mirror is twice that on an absorber. -/
theorem mirror_pressure (I c : ℝ) (hc : 0 < c) : 2 * I / c = 2 * (I / c) := by ring

end WikiPhysics.LaserIonAcceleration
