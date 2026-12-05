import WikiPhysics.Basic

/-!
# כיראליות (מושג כללי)

* In the plane, a reflection has determinant −1 and a rotation +1, so no rotation equals a
  reflection; two reflections make a rotation (determinant +1).
* Racemic mixtures: equal and opposite optical rotations cancel; enantiomeric excess from rotation.
* Helicity suppression in pion decay: `Γ(π→eν)/Γ(π→μν) = (mₑ/m_μ)² ((m_π² − mₑ²)/(m_π² − m_μ²))²
  ≈ 1.28 × 10⁻⁴` at tree level.
-/

namespace WikiPhysics.Chirality
open WikiPhysics

/-- Reflection across the x-axis. -/
def refl : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Rotation by θ. -/
noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem det_refl : refl.det = -1 := by
  simp [refl, Matrix.det_fin_two]

theorem det_rot (θ : ℝ) : (rot θ).det = 1 := by
  simp [rot, Matrix.det_fin_two] <;> nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Hence a reflection is never a rotation. -/
theorem refl_ne_rot (θ : ℝ) : refl ≠ rot θ := by
  intro h
  have := congrArg Matrix.det h
  rw [det_refl, det_rot] at this
  norm_num at this

/-- Two reflections compose to an orientation-preserving map (determinant +1). -/
theorem two_reflections : (refl * refl).det = 1 := by
  rw [Matrix.det_mul, det_refl]; norm_num

/-- A racemic mixture: rotations `+α` and `−α` in equal amounts sum to zero. -/
theorem racemic (α c : ℝ) : c * α + c * (-α) = 0 := by ring

/-- Enantiomeric excess: a mixture with fractions `x` and `1 − x` of the (+) and (−) forms rotates
by `(2x − 1)α`; so `ee = observed/α`. Example: 75% / 25% gives half the rotation. -/
theorem enantiomeric_excess (α x : ℝ) : x * α + (1 - x) * (-α) = (2 * x - 1) * α := by ring
theorem ee_example : (2 * 0.75 - 1 : ℝ) = 0.5 := by norm_num

/-! ### Pion decay -/

/-- Masses (MeV), measured. -/
axiom m_e' : ℝ
axiom m_e'_bar : (pm 0.51099895 0.00000001).mem m_e'
axiom m_mu : ℝ
axiom m_mu_bar : (pm 105.6583755 0.0000023).mem m_mu
axiom m_pi : ℝ
axiom m_pi_bar : (pm 139.57039 0.00018).mem m_pi

/-- Tree-level helicity-suppression ratio at the central values: between 1.28 and 1.29 × 10⁻⁴
(the measured value, 1.230 × 10⁻⁴, also includes radiative corrections of about −4%). -/
theorem pion_ratio_central :
    (1.28e-4 : ℝ) < (0.51099895 / 105.6583755) ^ 2 *
      ((139.57039 ^ 2 - 0.51099895 ^ 2) / (139.57039 ^ 2 - 105.6583755 ^ 2)) ^ 2 ∧
    (0.51099895 / 105.6583755) ^ 2 *
      ((139.57039 ^ 2 - 0.51099895 ^ 2) / (139.57039 ^ 2 - 105.6583755 ^ 2)) ^ 2 < (1.29e-4 : ℝ) := by
  constructor <;> norm_num

/-- Without the helicity factor `(mₑ/m_μ)²`, phase space alone would favour the electron:
`((m_π² − mₑ²)/(m_π² − m_μ²))²` is about 5.49. -/
theorem phase_space_alone :
    5.48 < ((139.57039 ^ 2 - 0.51099895 ^ 2) / (139.57039 ^ 2 - 105.6583755 ^ 2) : ℝ) ^ 2 ∧
    ((139.57039 ^ 2 - 0.51099895 ^ 2) / (139.57039 ^ 2 - 105.6583755 ^ 2) : ℝ) ^ 2 < 5.50 := by
  constructor <;> norm_num

end WikiPhysics.Chirality
