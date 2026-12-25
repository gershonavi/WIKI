import WikiPhysics.Basic

/-!
# Particle velocity in acoustics (מהירות חלקיקים)

**No experimental axiom.** The file checks the relations and the worked examples:
* plane wave `v = p/(ρc)`: with `ρc = 1.204 · 343.2 = 413.2128 Pa s/m`, `p = 1 Pa` gives
  `v ≈ 2.420 mm/s`; at the threshold of hearing (`20 μPa`) `v ≈ 4.84 × 10⁻⁸ m/s`;
* displacement `ξ = v/ω` and acceleration `a = ωv` at 1 kHz: `ξ ≈ 3.85 × 10⁻⁷ m`,
  `a ≈ 15.2 m/s²` (bounds via `π`);
* point-source near field: `|v|/(p/ρc) = √(1 + 1/(kr)²)`; for `kr = 0.183` the factor lies
  between 5.55 and 5.56.
-/

namespace WikiPhysics.ParticleVelocity

open Real

theorem impedance_air : (1.204:ℝ) * 343.2 = 413.2128 := by norm_num

theorem v_1Pa : (2.420e-3:ℝ) < 1 / 413.2128 ∧ (1:ℝ) / 413.2128 < 2.421e-3 := by
  constructor <;> norm_num

theorem v_threshold : (4.84e-8:ℝ) < 2e-5 / 413.2128 ∧ (2e-5:ℝ) / 413.2128 < 4.85e-8 := by
  constructor <;> norm_num

theorem displacement_1kHz : (3.85e-7:ℝ) < (1 / 413.2128) / (2 * π * 1000) ∧
    (1 / 413.2128) / (2 * π * 1000) < (3.86e-7:ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : (0:ℝ) < 2 * π * 1000 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem acceleration_1kHz : (15.2:ℝ) < (1 / 413.2128) * (2 * π * 1000) ∧
    (1 / 413.2128) * (2 * π * 1000) < (15.21:ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem near_field : (5.55:ℝ) < Real.sqrt (1 + 1 / 0.183 ^ 2) ∧ Real.sqrt (1 + 1 / 0.183 ^ 2) < (5.56:ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.ParticleVelocity
