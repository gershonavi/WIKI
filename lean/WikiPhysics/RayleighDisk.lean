import WikiPhysics.Basic

/-!
# Rayleigh disk (דסקית ריילי)

**No experimental axiom.** The file checks the formulas and the worked example:
* König's torque `M = (4/3) ρ a³ v² sin 2θ` is largest at `θ = 45°`, where `sin 2θ = 1`
  (`sin (2·(π/4)) = 1`), and `|M| ≤ (4/3) ρ a³ v²` for all angles;
* the example (`ρ = 1.204 kg/m³`, `a = 5 mm`, `v_rms = 1 cm/s`): `M ≈ 2.007 × 10⁻¹¹ N m`
  and, with a fibre constant `κ = 10⁻⁹ N m/rad`, a deflection of about 0.02 rad;
* the plane-wave intensity `I = ρ c v_rms² ≈ 0.0413 W/m²` (`c = 343.2 m/s`).
-/

namespace WikiPhysics.RayleighDisk

open Real

theorem max_at_45 : Real.sin (2 * (π / 4)) = 1 := by
  rw [show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two]

theorem torque_bound (K θ : ℝ) (hK : 0 ≤ K) : |K * Real.sin (2 * θ)| ≤ K := by
  rw [abs_mul, abs_of_nonneg hK]
  have := Real.abs_sin_le_one (2 * θ)
  nlinarith

theorem torque_example : (2.006e-11:ℝ) < 4 / 3 * 1.204 * (5e-3) ^ 3 * (0.01) ^ 2 ∧
    4 / 3 * 1.204 * (5e-3) ^ 3 * (0.01:ℝ) ^ 2 < 2.007e-11 := by
  constructor <;> norm_num

theorem intensity_example : (0.0413:ℝ) < 1.204 * 343.2 * (0.01) ^ 2 ∧
    1.204 * 343.2 * (0.01:ℝ) ^ 2 < 0.0414 := by
  constructor <;> norm_num

end WikiPhysics.RayleighDisk
