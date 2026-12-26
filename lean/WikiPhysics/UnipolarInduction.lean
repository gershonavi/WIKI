import Mathlib

/-!
# Unipolar (homopolar) induction — Faraday disc

No experimental axiom. Checked: `EMF = ∫₀ᵃ ω B r dr = ½ ω B a²`, the laboratory
example, the Io–Jupiter estimate `v B L`, and the pulsar estimate `½ ω B R²`
(illustrative inputs).
-/

namespace WikiPhysics.UnipolarInduction

open Real intervalIntegral

/-- The radial EMF of a rotating disc: `∫₀ᵃ ω B r dr = ω B a² / 2`. -/
theorem disc_emf (ω B a : ℝ) : ∫ r in (0:ℝ)..a, ω * B * r = ω * B * a ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- a = 0.1 m, B = 1 T, ω = 2π·50 s⁻¹: EMF = π/2 ∈ (1.5707, 1.5708) V. -/
theorem lab_example : (1.5707:ℝ) < 2 * π * 50 * 1 * (1 / 10) ^ 2 / 2 ∧
    2 * π * 50 * 1 * (1 / 10) ^ 2 / 2 < 1.5708 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Io: v = 57 km/s, B = 1.9 μT, L = 3640 km: EMF = 394 212 V. -/
theorem io_emf : (57000:ℝ) * (19 / 10000000) * 3640000 = 394212 := by norm_num

/-- Crab pulsar estimate: ½ · 190 · 10⁸ · (10⁴)² = 9.5 × 10¹⁷ V. -/
theorem pulsar_emf : (1/2:ℝ) * 190 * 10 ^ 8 * (10 ^ 4) ^ 2 = 95 * 10 ^ 16 := by norm_num

/-- The EMF grows with the square of the radius: doubling a quadruples it. -/
theorem radius_scaling (ω B a : ℝ) : ω * B * (2 * a) ^ 2 / 2 = 4 * (ω * B * a ^ 2 / 2) := by ring

end WikiPhysics.UnipolarInduction
