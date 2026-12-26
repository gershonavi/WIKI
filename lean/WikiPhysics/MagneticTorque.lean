import Mathlib

/-!
# Torque on a magnetic dipole

No experimental axiom: loop torque algebra, the energy–torque relation, and the
worked numbers (coil, compass needle, proton Larmor frequency with γ_p = 2.6752e8).
-/

namespace WikiPhysics.MagneticTorque

open Real

/-- Rectangular loop: two forces `I L B`, lever arms `(w/2) sin θ`: total `I (L w) B sin θ`. -/
theorem loop_torque (I L w B θ : ℝ) :
    2 * (I * L * B) * (w / 2 * Real.sin θ) = I * (L * w) * B * Real.sin θ := by ring

/-- Potential energy `U(θ) = -m B cos θ` gives the restoring torque `dU/dθ = m B sin θ`. -/
theorem energy_torque (m B θ : ℝ) :
    HasDerivAt (fun θ => -(m * B * Real.cos θ)) (m * B * Real.sin θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).const_mul (m * B)).neg
  convert h using 1
  ring

/-- Coil: N = 100, I = 0.5 A, A = 6 cm², B = 0.2 T: `m = 0.03 A m²`, `τ_max = 0.006 N m`. -/
theorem coil_example : (100:ℝ) * (1/2) * (6/10000) = 3/100 ∧ (3/100:ℝ) * (2/10) = 6/1000 := by
  constructor <;> norm_num

/-- Compass needle: `T = 2π √(I/(m B))` with I = 1e-6, m = 0.1, B = 2e-5: √0.5 ∈ (0.7071, 0.7072). -/
theorem sqrt_half : (0.7071:ℝ) < Real.sqrt (1e-6 / (0.1 * 2e-5)) ∧
    Real.sqrt (1e-6 / (0.1 * 2e-5)) < 0.7072 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem compass_period : (4.44:ℝ) < 2 * π * Real.sqrt (1e-6 / (0.1 * 2e-5)) ∧
    2 * π * Real.sqrt (1e-6 / (0.1 * 2e-5)) < 4.45 := by
  obtain ⟨h1, h2⟩ := sqrt_half
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Proton Larmor frequency in 1.5 T: `γ B / (2π) ∈ (63.8, 63.9)` MHz. -/
theorem larmor : (63.8e6:ℝ) < 2.6752e8 * 1.5 / (2 * π) ∧ 2.6752e8 * 1.5 / (2 * π) < 63.9e6 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 2 * π := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.MagneticTorque
