import Mathlib

/-!
# Vortex lines and tubes

No experimental axiom. Checked: vorticity of solid-body rotation (= 2Ω, with
derivatives), the circulation of a Rankine vortex outside its core, vortex stretching
(ω A = const), and the tornado example.
-/

namespace WikiPhysics.VortexLine

open Real

/-- Solid-body rotation `v = (-Ω y, Ω x)`: `∂v_y/∂x = Ω`, `∂v_x/∂y = -Ω`, so `ω_z = 2Ω`. -/
theorem solid_body (Ω x y : ℝ) :
    HasDerivAt (fun x => Ω * x) Ω x ∧ HasDerivAt (fun y => -(Ω * y)) (-Ω) y ∧ Ω - (-Ω) = 2 * Ω := by
  refine ⟨?_, ?_, by ring⟩
  · simpa using (hasDerivAt_id x).const_mul Ω
  · simpa using ((hasDerivAt_id y).const_mul Ω).neg

/-- Rankine vortex outside the core: circulation `2πr · Γ/(2πr) = Γ`, independent of r. -/
theorem rankine_circulation (Γ r : ℝ) (hr : r ≠ 0) : 2 * π * r * (Γ / (2 * π * r)) = Γ := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

/-- Vortex stretching (incompressible, inviscid): `ω₁ A₁ = ω₂ A₂`; halving the area doubles ω. -/
theorem stretching (ω₁ A₁ : ℝ) (hA : A₁ ≠ 0) : ω₁ * A₁ / (A₁ / 2) = 2 * ω₁ := by
  first | (field_simp; ring) | field_simp

/-- Tornado: core radius 50 m, peak wind 60 m/s ⇒ `Γ = 2π · 50 · 60 ∈ (18849, 18850)` m²/s. -/
theorem tornado : (18849:ℝ) < 2 * π * 50 * 60 ∧ 2 * π * 50 * 60 < 18850 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

/-- Wind at 500 m from the axis: `Γ/(2π r) = 50·60/500 = 6` m/s. -/
theorem tornado_far : (50:ℝ) * 60 / 500 = 6 := by norm_num

end WikiPhysics.VortexLine
