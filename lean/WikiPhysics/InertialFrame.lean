import WikiPhysics.Basic

/-!
# מערכת ייחוס אינרציאלית (Inertial frame of reference)
-/

namespace WikiPhysics.InertialFrame
open WikiPhysics

/-! ## Galilean transformation preserves acceleration -/

/-- Position seen from a frame moving at constant velocity `v`: x' = x − v t − x₀. -/
def galilean (x : ℝ → ℝ) (v x0 : ℝ) : ℝ → ℝ := fun t => x t - v * t - x0

/-- Velocities differ by the constant `v`: x'̇ = ẋ − v. -/
theorem velocity_shift (x : ℝ → ℝ) (hd : Differentiable ℝ x) (v x0 : ℝ) :
    deriv (galilean x v x0) = fun s => deriv x s - v := by
  funext s
  unfold galilean
  have := ((hd s).hasDerivAt.sub ((hasDerivAt_id s).const_mul v)).sub_const x0
  simpa using this.deriv

/-- Accelerations agree in two inertial frames: differentiate `velocity_shift` once more. -/
theorem acceleration_invariant (x : ℝ → ℝ) (hd : Differentiable ℝ x)
    (hd2 : Differentiable ℝ (deriv x)) (v x0 t : ℝ) :
    deriv (deriv (galilean x v x0)) t = deriv (deriv x) t := by
  rw [velocity_shift x hd v x0]
  have := (hd2 t).hasDerivAt.sub_const v
  simpa using this.deriv

/-! ## The two-car example -/

/-- 200 m apart, closing at 30 − 22 = 8 m/s: 25 s. -/
theorem catch_up_time : (200 : ℝ) / (30 - 22) = 25 := by norm_num

/-! ## Acceleration in an accelerating (non-rotating) frame: a' = a − A -/

theorem accel_frame (r R r' : ℝ → ℝ) (h : ∀ t, r t = R t + r' t)
    (hR : Differentiable ℝ R) (hr' : Differentiable ℝ r') (t : ℝ) :
    deriv r t = deriv R t + deriv r' t := by
  have : r = fun s => R s + r' s := funext h
  rw [this]
  exact deriv_add (hR t) (hr' t)

/-! ## Rotation of the universe: at most one turn per 6 × 10¹³ years -/

/-- 2π / (6 × 10¹³) rad/yr is about 10⁻¹³ rad/yr. -/
theorem rotation_bound : 1e-13 < 2 * Real.pi / 6e13 ∧ 2 * Real.pi / 6e13 < 1.4e-13 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_le_four
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-! ## Centripetal accelerations: Earth around the Sun vs Sun around the Galaxy

Measured inputs (axioms with error bars). -/

/-- Earth's mean orbital speed, m/s: 29.78 ± 0.01 km/s. -/
axiom vE : ℝ
axiom vE_bar : 29.77e3 ≤ vE ∧ vE ≤ 29.79e3
/-- Sun's distance to the Galactic Centre: 8.18 ± 0.04 kpc (1 kpc = 3.0857 × 10¹⁹ m). -/
axiom R0 : ℝ
axiom R0_bar : 8.14 * 3.0857e19 ≤ R0 ∧ R0 ≤ 8.22 * 3.0857e19
/-- Sun's orbital speed around the Galactic Centre: 230 ± 10 km/s. -/
axiom vS : ℝ
axiom vS_bar : 220e3 ≤ vS ∧ vS ≤ 240e3

/-- 1 astronomical unit (exact, m). -/
def au : ℝ := 149597870700

noncomputable def ratio : ℝ := (vE ^ 2 / au) / (vS ^ 2 / R0)

/-- "About thirty million times": the ratio lies between 2.4 × 10⁷ and 3.3 × 10⁷. -/
theorem ratio_about_thirty_million : 2.4e7 < ratio ∧ ratio < 3.3e7 := by
  obtain ⟨a1, a2⟩ := vE_bar
  obtain ⟨b1, b2⟩ := R0_bar
  obtain ⟨c1, c2⟩ := vS_bar
  have hvE : 0 < vE := by linarith
  have hR0 : 0 < R0 := by nlinarith
  have hvS : 0 < vS := by linarith
  have key : ratio = vE ^ 2 * R0 / (au * vS ^ 2) := by
    unfold ratio; field_simp
  rw [key]
  have hden : 0 < au * vS ^ 2 := by unfold au; positivity
  constructor
  · rw [lt_div_iff₀ hden]
    have : 2.4e7 * (au * vS ^ 2) ≤ 2.4e7 * (au * (240e3) ^ 2) := by
      unfold au; gcongr
    have : (29.77e3) ^ 2 * (8.14 * 3.0857e19) ≤ vE ^ 2 * R0 := by gcongr
    unfold au at *
    norm_num at *
    linarith
  · rw [div_lt_iff₀ hden]
    have : 3.3e7 * (au * (220e3) ^ 2) ≤ 3.3e7 * (au * vS ^ 2) := by
      unfold au; gcongr
    have : vE ^ 2 * R0 ≤ (29.79e3) ^ 2 * (8.22 * 3.0857e19) := by gcongr
    unfold au at *
    norm_num at *
    linarith

end WikiPhysics.InertialFrame
