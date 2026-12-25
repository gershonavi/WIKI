import Mathlib

/-!
# Plasma lens

No experimental axiom: magnetostatics of the active plasma lens and the article's
worked numbers (I = 500 A, R = 0.5 mm; 1 GeV electrons; ion-channel gradient at
n = 10^23 m⁻³).
-/

namespace WikiPhysics.PlasmaLens

open Real

/-- Ampère's law inside a uniform current: `B(r) = μ0 I (r²/R²) / (2π r) = μ0 I r / (2π R²)`. -/
theorem ampere_inside (μ0 I r R : ℝ) (hr : r ≠ 0) (hR : R ≠ 0) :
    μ0 * I * (r ^ 2 / R ^ 2) / (2 * π * r) = μ0 * I * r / (2 * π * R ^ 2) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

/-- Focusing gradient `g = μ0 I / (2π R²)` with μ0 = 4π·10⁻⁷: exactly 400 T/m. -/
theorem gradient_example : 4 * π * 1e-7 * 500 / (2 * π * (5e-4) ^ 2) = 400 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-- Thin-lens focal length `f = 1/(k L)` with k = 0.2998·400 m⁻² (1 GeV), L = 3 cm:
f ∈ (0.277, 0.279) m. -/
theorem focal_length : (0.277:ℝ) < 1 / (0.2998 * 400 * 0.03) ∧ 1 / (0.2998 * 400 * 0.03) < (0.279:ℝ) := by
  constructor <;> norm_num

/-- Passive/ion-channel lens: `μ0 e n c / 2 = e n / (2 ε0 c)` when `μ0 ε0 c² = 1`. -/
theorem gradient_equiv (μ0 ε0 c e n : ℝ) (hε : ε0 ≠ 0) (hc : c ≠ 0) (h : μ0 * ε0 * c ^ 2 = 1) :
    μ0 * e * n * c / 2 = e * n / (2 * ε0 * c) := by
  have hμ : μ0 = 1 / (ε0 * c ^ 2) := by
    field_simp; linarith
  rw [hμ]
  first | (field_simp; ring) | field_simp

/-- Ion-channel gradient at n = 10^23 m⁻³: `e n / (2 ε0 c) ∈ (3.01, 3.03) × 10^6 T/m`. -/
theorem ion_channel_gradient :
    (3.01e6:ℝ) < 1.602176634e-19 * 1e23 / (2 * 8.8541878128e-12 * 299792458) ∧
    1.602176634e-19 * 1e23 / (2 * 8.8541878128e-12 * 299792458) < (3.03e6:ℝ) := by
  constructor <;> norm_num

end WikiPhysics.PlasmaLens
