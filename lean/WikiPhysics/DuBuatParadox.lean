import Mathlib

/-!
# Du Buat's paradox

No experimental axiom. Checked: Galilean invariance of the advective terms
(`u' = u - V` in a frame moving with V), the mean dynamic pressure of a turbulent
stream `⟨(U+u')²⟩ = U²(1 + I²)`, and the sphere-drag example.
-/

namespace WikiPhysics.DuBuatParadox

open Real

/-- In a frame moving with V: `u'_t + u' u'_x = (u_t + V u_x) + (u - V) u_x = u_t + u u_x`. -/
theorem galilean (ut ux u V : ℝ) : (ut + V * ux) + (u - V) * ux = ut + u * ux := by ring

/-- Mean square velocity with zero-mean fluctuations: `U² + 2U⟨u'⟩ + ⟨u'²⟩ = U²(1 + I²)`. -/
theorem dynamic_pressure (U I : ℝ) : U ^ 2 + 2 * U * 0 + (I * U) ^ 2 = U ^ 2 * (1 + I ^ 2) := by ring

/-- 10 % turbulence raises the mean dynamic pressure by 1 %. -/
theorem ten_percent : (1:ℝ) + (1 / 10) ^ 2 = 101 / 100 := by norm_num

/-- Sphere, d = 10 cm, U = 1 m/s in water, C_d = 0.47: F = ½ρ C_d π r² U² ∈ (1.84, 1.85) N. -/
theorem sphere_drag : (1.84:ℝ) < 1 / 2 * 1000 * 0.47 * (π * 0.05 ^ 2) * 1 ^ 2 ∧
    1 / 2 * 1000 * 0.47 * (π * 0.05 ^ 2) * 1 ^ 2 < 1.85 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Drag ratio if the drag crisis is triggered (C_d 0.47 → 0.1): factor 4.7. -/
theorem crisis_ratio : (0.47:ℝ) / 0.1 = 4.7 := by norm_num

end WikiPhysics.DuBuatParadox
