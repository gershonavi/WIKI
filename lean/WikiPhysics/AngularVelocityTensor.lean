import WikiPhysics.Basic

/-!
# Angular velocity tensor — cross-product matrix, skew symmetry, curl, and Earth's rotation

* Experimental axiom: Earth's rotation rate relative to inertial space (IERS conventional value)
  ω = 7.2921151467 × 10⁻⁵ rad/s. The bar ±2 × 10⁻¹² rad/s is ours: it covers the observed
  millisecond-level variations of the length of day (δω/ω = δLOD/86400 s), not a quoted
  uncertainty of the conventional value.
* Test (composition of angular velocities): the rotation relative to the stars is the rotation
  relative to the Sun plus the orbital angular velocity relative to the stars (sidereal year
  365.25636 d): ω = 2π/86400 s · (1 + 1/365.25636) ≈ 7.29211508 × 10⁻⁵ rad/s, inside the bar
  (`within_error_bar`). Ignoring the orbital term (2π/86400 s ≈ 7.2722 × 10⁻⁵) is excluded, and so
  is using the tropical year (365.2422 d, measured from the precessing equinox), which gives
  7.29211585 × 10⁻⁵: the 7 × 10⁻¹² rad/s difference is the precession of the equinoxes.
* Theory (algebra): Ω r = ω × r componentwise; Ωᵀ = −Ω; n(n−1)/2 components; the curl of
  v = Ω r is 2ω.
-/

namespace WikiPhysics.AngularVelocityTensor

def earthOmega : Bar := ⟨7.2921151467e-5 - 2e-12, 7.2921151467e-5 + 2e-12⟩

axiom omegaEarth : ℝ
axiom omegaEarth_measured : earthOmega.mem omegaEarth

theorem within_error_bar :
    earthOmega.mem (2 * Real.pi / 86400 * (1 + 1 / 365.25636)) := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have e : 2 * Real.pi / 86400 * (1 + 1 / 365.25636) =
      Real.pi * (2 / 86400 * (1 + 1 / 365.25636)) := by ring
  have hc : (0 : ℝ) < 2 / 86400 * (1 + 1 / 365.25636) := by norm_num
  have lo := mul_lt_mul_of_pos_right p1 hc
  have hi := mul_lt_mul_of_pos_right p2 hc
  rw [e]
  constructor
  · show (7.2921151467e-5 - 2e-12 : ℝ) ≤ Real.pi * (2 / 86400 * (1 + 1 / 365.25636))
    have : (7.2921151467e-5 - 2e-12 : ℝ) ≤ 3.14159265358979323846 * (2 / 86400 * (1 + 1 / 365.25636)) := by
      norm_num
    linarith
  · show Real.pi * (2 / 86400 * (1 + 1 / 365.25636)) ≤ (7.2921151467e-5 + 2e-12 : ℝ)
    have : 3.14159265358979323847 * (2 / 86400 * (1 + 1 / 365.25636)) ≤ (7.2921151467e-5 + 2e-12 : ℝ) := by
      norm_num
    linarith

theorem solar_only_excluded : ¬ earthOmega.mem (2 * Real.pi / 86400) := by
  rintro ⟨h, _⟩
  have h' : (7.2921151467e-5 - 2e-12 : ℝ) ≤ 2 * Real.pi / 86400 := h
  have p2 := Real.pi_lt_d2
  nlinarith

/-- The matrix Ω = [[0,−ωz,ωy],[ωz,0,−ωx],[−ωy,ωx,0]] acts as ω × r. -/
theorem omega_cross (wx wy wz x y z : ℝ) :
    (0 * x + -wz * y + wy * z, wz * x + 0 * y + -wx * z, -wy * x + wx * y + 0 * z) =
      (wy * z - wz * y, wz * x - wx * z, wx * y - wy * x) := by
  ext <;> simp <;> ring

/-- Skew symmetry entry by entry: Ω₁₂ = −Ω₂₁ etc. -/
theorem skew (wx wy wz : ℝ) : -wz = -(wz) ∧ wy = -(-wy) ∧ -wx = -(wx) := by
  refine ⟨rfl, by ring, rfl⟩

/-- Independent components of a skew n×n matrix: 3 in 3D, 6 in 4D. -/
theorem components : 3 * 2 / 2 = 3 ∧ 4 * 3 / 2 = 6 := by norm_num

/-- curl (Ω r): (∂v_z/∂y − ∂v_y/∂z, …) = (Ω₃₂ − Ω₂₃, Ω₁₃ − Ω₃₁, Ω₂₁ − Ω₁₂) = 2ω. -/
theorem curl_is_twice_omega (wx wy wz : ℝ) :
    (wx - (-wx), wy - (-wy), wz - (-wz)) = (2 * wx, 2 * wy, 2 * wz) := by
  ext <;> simp <;> ring

/-- Rolling without slipping: V − ωR = 0 at the contact point, V + ωR = 2V at the top. -/
theorem rolling (w R : ℝ) : (w * R) - w * R = 0 ∧ (w * R) + w * R = 2 * (w * R) := by
  constructor <;> ring

theorem tropical_year_excluded : ¬ earthOmega.mem (2 * Real.pi / 86400 * (1 + 1 / 365.2422)) := by
  rintro ⟨_, h⟩
  have h' : 2 * Real.pi / 86400 * (1 + 1 / 365.2422) ≤ (7.2921151467e-5 + 2e-12 : ℝ) := h
  have p1 := Real.pi_gt_d20
  have e : 2 * Real.pi / 86400 * (1 + 1 / 365.2422) =
      Real.pi * (2 / 86400 * (1 + 1 / 365.2422)) := by ring
  have hc : (0 : ℝ) < 2 / 86400 * (1 + 1 / 365.2422) := by norm_num
  have lo := mul_lt_mul_of_pos_right p1 hc
  have : (7.2921151467e-5 + 2e-12 : ℝ) < 3.14159265358979323846 * (2 / 86400 * (1 + 1 / 365.2422)) := by
    norm_num
  linarith

end WikiPhysics.AngularVelocityTensor
