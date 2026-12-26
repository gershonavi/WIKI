import Mathlib

/-!
# Ampère's equivalence theorem (current loop ≡ magnetic shell)

No experimental axiom. Checked on the axis of a circular loop: the shell potential
`φ = (I/2)(1 - z/√(z²+R²))` (I Ω / 4π) gives, by differentiation, the Biot–Savart
field `B = μ0 I R² / (2 (z²+R²)^{3/2})`; the centre value `μ0 I/(2R)`; and numbers.
-/

namespace WikiPhysics.AmpereShellTheorem

open Real

/-- `d/dz [z / √(z²+R²)] = R² / ((z²+R²) √(z²+R²))`. -/
theorem deriv_axis (z R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun z => z / Real.sqrt (z ^ 2 + R ^ 2))
      (R ^ 2 / ((z ^ 2 + R ^ 2) * Real.sqrt (z ^ 2 + R ^ 2))) z := by
  have hpos : 0 < z ^ 2 + R ^ 2 := by positivity
  have hs : 0 < Real.sqrt (z ^ 2 + R ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2 + R ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id z).pow 2).add_const (R ^ 2)
  have h2 := h1.sqrt hpos.ne'
  have h3 := (hasDerivAt_id z).div h2 hs.ne'
  convert h3 using 1
  have hsq : Real.sqrt (z ^ 2 + R ^ 2) ^ 2 = z ^ 2 + R ^ 2 := Real.sq_sqrt hpos.le
  field_simp
  rw [hsq]
  ring

/-- At the centre (z = 0): `R² / (R² · √(R²)) = 1/R`, so B = μ0 I / (2R). -/
theorem centre (R : ℝ) (hR : 0 < R) : R ^ 2 / ((0 ^ 2 + R ^ 2) * Real.sqrt (0 ^ 2 + R ^ 2)) = 1 / R := by
  have : Real.sqrt (0 ^ 2 + R ^ 2) = R := by
    rw [show (0:ℝ) ^ 2 + R ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR.le]
  rw [this]
  first | (field_simp; ring) | field_simp

/-- Numbers: R = 0.1 m, I = 10 A: `μ0 I / (2R) ∈ (6.28, 6.29) × 10⁻⁵ T`. -/
theorem centre_value : (6.28e-5:ℝ) < 4 * π * 1e-7 * 10 / (2 * 0.1) ∧
    4 * π * 1e-7 * 10 / (2 * 0.1) < 6.29e-5 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- The shell potential jumps by exactly I across the shell (Ω jumps by 4π). -/
theorem potential_jump (I Ω : ℝ) : I * (Ω + 4 * π) / (4 * π) - I * Ω / (4 * π) = I := by
  have : (4:ℝ) * π ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

end WikiPhysics.AmpereShellTheorem
