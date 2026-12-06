import WikiPhysics.Basic

/-!
# Rotation operator (quantum mechanics) — worked numbers

Spin ½ rotated about y by θ: D(y,θ) = cos(θ/2) − i sin(θ/2) σ_y = [[cos θ/2, −sin θ/2], [sin θ/2, cos θ/2]].
Acting on |z+⟩ = (1,0) gives (cos θ/2, sin θ/2); the probability of still finding +z is cos²(θ/2).
-/

namespace WikiPhysics.RotationOperator

/-- θ = 60°: P(+z) = cos²(30°) = 3/4. -/
theorem prob_60 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- θ = 90°: P(+z) = cos²(45°) = 1/2 — the state is |x+⟩. -/
theorem prob_90 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- θ = 2π: the diagonal entry cos(θ/2) = cos π = −1, so D(y, 2π) = −1. -/
theorem full_turn : Real.cos (2 * Real.pi / 2) = -1 := by
  rw [mul_div_cancel_left₀ _ (two_ne_zero)]; exact Real.cos_pi

/-- θ = 4π: cos 2π = 1, so D(y, 4π) = +1. -/
theorem double_turn : Real.cos (4 * Real.pi / 2) = 1 := by
  rw [show 4 * Real.pi / 2 = 2 * Real.pi by ring]; exact Real.cos_two_pi

/-- Unitarity of the spin-½ rotation: cos² + sin² = 1 for each column. -/
theorem column_norm (θ : ℝ) : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq _

/-- Larmor rotation of a neutron (γ = 1.832e8 rad s⁻¹ T⁻¹) by 4π while crossing 1 cm at 2200 m/s:
B = 4π / (γ t) is between 15.0 and 15.2 mT. -/
theorem larmor_field :
    (0.0150 : ℝ) < 4 * Real.pi / (1.832e8 * (0.01 / 2200)) ∧
    4 * Real.pi / (1.832e8 * (0.01 / 2200)) < (0.0152 : ℝ) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Werner, Colella, Overhauser, Eagen (1975): precession angle for which the neutron's
interference pattern repeats (degrees). -/
axiom alpha_werner : ℝ
axiom alpha_werner_measured : (pm 704 38).mem alpha_werner

/-- exp(−iθ S/ħ) with S = ħσ/2 has period 4π = 720°: inside the error bar. -/
theorem spin_half_within_error_bar : (pm 704 38).mem 720 := by constructor <;> norm_num

/-- A period of 360° (as for orbital angular momentum, integer ℓ) is excluded. -/
theorem integer_spin_excluded : ¬ (pm 704 38).mem 360 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.RotationOperator
