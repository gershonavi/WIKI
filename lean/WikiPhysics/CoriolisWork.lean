import Mathlib

/-!
# Work of the Coriolis force

No experimental axiom. Checked: `(Ω × v) · v = 0` componentwise (zero power), kinetic
energy conservation under `u̇ = f v, v̇ = -f u`, and the Eötvös-effect example
(`2 Ω V cos φ` at 45°, V = 10 m/s).
-/

namespace WikiPhysics.CoriolisWork

open Real

/-- Power of the Coriolis force: `(Ω × v) · v = 0`. -/
theorem zero_power (a1 a2 a3 v1 v2 v3 : ℝ) :
    (a2 * v3 - a3 * v2) * v1 + (a3 * v1 - a1 * v3) * v2 + (a1 * v2 - a2 * v1) * v3 = 0 := by ring

/-- `d/dt (u² + v²)/2 = u (f v) + v (-f u) = 0`. -/
theorem energy_rate (u v f : ℝ) : u * (f * v) + v * (-(f * u)) = 0 := by ring

/-- Eötvös effect: `2 Ω V cos 45° = Ω V √2` with Ω = 7.2921e-5, V = 10:
∈ (1.0312, 1.0313) × 10⁻³ m/s² (≈ 103 mGal). -/
theorem eotvos : (1.0312e-3:ℝ) < 2 * 7.2921e-5 * 10 * Real.cos (π / 4) ∧
    2 * 7.2921e-5 * 10 * Real.cos (π / 4) < 1.0313e-3 := by
  rw [Real.cos_pi_div_four]
  have h1 : (1.41421:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- Eastward vs westward travel: the apparent-weight difference is `4 Ω V cos φ` (twice the shift). -/
theorem east_west (Ω V φ : ℝ) : 2 * Ω * V * Real.cos φ - 2 * Ω * (-V) * Real.cos φ = 4 * Ω * V * Real.cos φ := by ring

end WikiPhysics.CoriolisWork
