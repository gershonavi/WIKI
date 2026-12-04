import WikiPhysics.Basic

/-!
# מבוא לתורת הכיול (Introduction to gauge theory)
-/

namespace WikiPhysics.GaugeIntro

/-- Electrostatics in one dimension: E = −dV/dx. Adding a constant to the potential
(a global gauge transformation) does not change the field. -/
theorem field_unchanged (V : ℝ → ℝ) (C x : ℝ) :
    -deriv (fun y => V y + C) x = -deriv V x := by
  rw [deriv_add_const]

/-- Only potential *differences* are measurable: they are unchanged by V ↦ V + C. -/
theorem difference_unchanged (V : ℝ → ℝ) (C a b : ℝ) :
    (V a + C) - (V b + C) = V a - V b := by ring

/-- Charge conservation argument: creating charge q at potential V₁ and destroying it at V₂
would release q (V₂ − V₁) of energy if creation cost q V₁ and destruction returned q V₂;
the net energy is zero for every closed process only if V₁ = V₂ or q = 0. -/
theorem free_energy_unless_conserved (q V₁ V₂ : ℝ) (hq : q ≠ 0) (hV : V₁ ≠ V₂) :
    q * V₂ - q * V₁ ≠ 0 := by
  have : q * V₂ - q * V₁ = q * (V₂ - V₁) := by ring
  rw [this]
  exact mul_ne_zero hq (sub_ne_zero.mpr (Ne.symm hV))

/-- U(1) is abelian: adding phases does not depend on the order. -/
theorem u1_abelian (θ φ : ℝ) : θ + φ = φ + θ := add_comm θ φ

/-- Phases wrap around every 360°. -/
theorem phase_wrap : (365 : ℤ) % 360 = 5 := by norm_num

end WikiPhysics.GaugeIntro
