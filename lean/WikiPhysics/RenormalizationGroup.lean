import WikiPhysics.Basic

/-!
# Renormalization group — worked numbers
-/

namespace WikiPhysics.RenormalizationGroup

/-- 1D Ising decimation. With x = e^{2K}, summing out the middle spin gives
e^{2K'} = cosh 2K = (x² + 1)/(2x), and then tanh K' = tanh² K, i.e.
(y - 1)/(y + 1) = ((x - 1)/(x + 1))² for y = (x² + 1)/(2x). -/
theorem decimation_tanh (x : ℝ) (hx : 0 < x) :
    ((x ^ 2 + 1) / (2 * x) - 1) / ((x ^ 2 + 1) / (2 * x) + 1) = ((x - 1) / (x + 1)) ^ 2 := by
  have h1 : x + 1 ≠ 0 := by linarith
  have h2 : 2 * x ≠ 0 := by positivity
  have h3 : (x ^ 2 + 1) / (2 * x) + 1 = (x + 1) ^ 2 / (2 * x) := by
    field_simp; ring
  have h4 : (x ^ 2 + 1) / (2 * x) - 1 = (x - 1) ^ 2 / (2 * x) := by
    field_simp; ring
  rw [h3, h4, div_pow]
  first
    | exact div_div_div_cancel_right₀ h2 _ _
    | (field_simp)
    | (field_simp; ring)

/-- The coupling always decreases (0 < t < 1 ⇒ t² < t): no phase transition in 1D. -/
theorem flows_to_zero (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : t ^ 2 < t := by nlinarith

/-- Starting from tanh K = 0.76159 (K = 1): the next two couplings. -/
theorem iterate_values : (0.76159 : ℝ) ^ 2 = 0.5800193281 ∧ (0.5800193281 : ℝ) ^ 2 < 0.3365 := by
  constructor <;> norm_num

/-- Block spins: ten 2×2 blockings reduce a 1024 × 1024 lattice to one block. -/
theorem ten_blockings : (4 : ℕ) ^ 10 = 1024 * 1024 := by norm_num

/-- QCD one-loop coefficient with 5 flavours, b₀ = (33 - 2·5)/(12π) ∈ (0.61, 0.611). -/
theorem b0_bounds : (0.61 : ℝ) < 23 / (12 * Real.pi) ∧ 23 / (12 * Real.pi) < (0.611 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Rb₂CoF₄ (Samuelsen 1973, neutron scattering): order-parameter exponent β. -/
axiom beta_Rb2CoF4 : ℝ
axiom beta_Rb2CoF4_measured : (pm 0.119 0.008).mem beta_Rb2CoF4

/-- Universality: the exact 2D Ising value β = 1/8 lies inside the error bar. -/
theorem ising2d_within_error_bar : (pm 0.119 0.008).mem (1 / 8) := by constructor <;> norm_num

/-- Mean-field (Landau) β = 1/2 is excluded. -/
theorem mean_field_excluded : ¬ (pm 0.119 0.008).mem (1 / 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- The 3D Ising value β ≈ 0.326 is excluded: dimension matters. -/
theorem ising3d_excluded : ¬ (pm 0.119 0.008).mem 0.326 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.RenormalizationGroup
