import Mathlib

/-!
# Vacillation in the rotating annulus — regime parameters

No experimental axiom: thermal Rossby number and Taylor number for an illustrative
water annulus (L = 5.5 cm gap, d = 14 cm depth, ΔT = 10 K, α = 2.07e-4 /K, ν = 1e-6 m²/s).
-/

namespace WikiPhysics.Vacillation

/-- Thermal Rossby number `Ro_T = g α ΔT d / (Ω² L²)`. -/
noncomputable def RoT (g α dT d Ω L : ℝ) : ℝ := g * α * dT * d / (Ω ^ 2 * L ^ 2)

/-- Taylor number `Ta = 4 Ω² L⁵ / (ν² d)`. -/
noncomputable def Ta (Ω L ν d : ℝ) : ℝ := 4 * Ω ^ 2 * L ^ 5 / (ν ^ 2 * d)

theorem RoT_omega1 : (0.93:ℝ) < RoT 9.81 2.07e-4 10 0.14 1 0.055 ∧ RoT 9.81 2.07e-4 10 0.14 1 0.055 < 0.95 := by
  unfold RoT; constructor <;> norm_num

theorem RoT_omega3 : (0.10:ℝ) < RoT 9.81 2.07e-4 10 0.14 3 0.055 ∧ RoT 9.81 2.07e-4 10 0.14 3 0.055 < 0.11 := by
  unfold RoT; constructor <;> norm_num

theorem Ta_omega3 : (1.29e8:ℝ) < Ta 3 0.055 1e-6 0.14 ∧ Ta 3 0.055 1e-6 0.14 < 1.30e8 := by
  unfold Ta; constructor <;> norm_num

/-- Tripling the rotation rate divides Ro_T by 9 and multiplies Ta by 9. -/
theorem rotation_scaling (g α dT d Ω L ν : ℝ) (hΩ : Ω ≠ 0) (hL : L ≠ 0) (hν : ν ≠ 0) (hd : d ≠ 0) :
    RoT g α dT d (3 * Ω) L = RoT g α dT d Ω L / 9 ∧ Ta (3 * Ω) L ν d = 9 * Ta Ω L ν d := by
  unfold RoT Ta
  constructor
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp | ring

end WikiPhysics.Vacillation
