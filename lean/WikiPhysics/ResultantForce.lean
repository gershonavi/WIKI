import WikiPhysics.Basic

/-!
# Resultant force — worked numbers
-/

namespace WikiPhysics.ResultantForce

/-- Three parallel loads on a beam: 200 N at 0 m, 300 N at 2 m, 500 N at 5 m.
Resultant 1000 N acting at x = 3.1 m. -/
theorem parallel_loads : (200 + 300 + 500 : ℝ) = 1000 ∧ (0 * 200 + 2 * 300 + 5 * 500 : ℝ) / 1000 = 3.1 := by
  constructor <;> norm_num

/-- Planar example: F₁ = (3,0) N at (0,1) m, F₂ = (0,4) N at (2,0) m.
Torque about the origin τ = Σ (x F_y - y F_x) = -3 + 8 = 5 N·m; |F| = 5 N;
the line of action 4x - 3y = 5 passes through (2,1), where the original lines cross. -/
theorem planar : ((0 : ℝ) * 0 - 1 * 3) + (2 * 4 - 0 * 0) = 5 ∧ Real.sqrt (3 ^ 2 + 4 ^ 2) = 5 ∧
    (4 : ℝ) * 2 - 3 * 1 = 5 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- Sliding the point of application along the line of action (R → R + kF) does not change the
torque: two forces in the plane, z-component of the cross product. -/
theorem slide_invariance (x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ X Y k : ℝ) :
    ((x₁ - (X + k * (a₁ + a₂))) * b₁ - (y₁ - (Y + k * (b₁ + b₂))) * a₁) +
    ((x₂ - (X + k * (a₁ + a₂))) * b₂ - (y₂ - (Y + k * (b₁ + b₂))) * a₂) =
    ((x₁ - X) * b₁ - (y₁ - Y) * a₁) + ((x₂ - X) * b₂ - (y₂ - Y) * a₂) := by ring

/-- A couple: equal and opposite forces give zero net force and a torque independent of the
reference point. -/
theorem couple (F d c : ℝ) : (c + d) * F - c * F = F * d := by ring

/-- Wrench example: F = (0,0,10) N, T = (0,-10,5) N·m. Pitch p = F·T/F² = 0.5 m and the
screw axis passes through R = F × T⊥ / F² = (1,0,0). -/
theorem wrench : ((0 : ℝ) * 0 + 0 * (-10) + 10 * 5) / (10 ^ 2) = 0.5 ∧
    ((0 : ℝ) * 0 - 10 * (-10)) / 100 = 1 := by
  constructor <;> norm_num

/-- Measured centripetal accelerations (m/s²): of the Earth around the Sun (v²/r with
v = 29.78 km/s, r = 1.496e11 m), and of the Moon around the Earth (4π²r/T²). -/
axiom a_sun : ℝ
axiom a_sun_measured : (pm 0.00593 0.00001).mem a_sun
axiom a_earth : ℝ
axiom a_earth_measured : (pm 0.002724 0.00001).mem a_earth

/-- At full moon the two pulls on the Moon are opposite; the resultant points to the Sun for
every value inside the error bars, so the Moon's path around the Sun is always concave toward it. -/
theorem resultant_sunward : 0 < a_sun - a_earth := by
  obtain ⟨h1, h2⟩ := a_sun_measured
  obtain ⟨h3, h4⟩ := a_earth_measured
  change (0.00593 : ℝ) - 0.00001 ≤ a_sun at h1
  change a_earth ≤ (0.002724 : ℝ) + 0.00001 at h4
  linarith

theorem resultant_within_error_bar : (pm 0.003206 0.00002).mem (a_sun - a_earth) := by
  obtain ⟨h1, h2⟩ := a_sun_measured
  obtain ⟨h3, h4⟩ := a_earth_measured
  change (0.00593 : ℝ) - 0.00001 ≤ a_sun at h1
  change a_sun ≤ (0.00593 : ℝ) + 0.00001 at h2
  change (0.002724 : ℝ) - 0.00001 ≤ a_earth at h3
  change a_earth ≤ (0.002724 : ℝ) + 0.00001 at h4
  constructor
  · show (0.003206 : ℝ) - 0.00002 ≤ a_sun - a_earth; linarith
  · show a_sun - a_earth ≤ (0.003206 : ℝ) + 0.00002; linarith

/-- "The Moon orbits the Earth, so the net force on it points to the Earth" (negative value) is
excluded. -/
theorem earthward_excluded : ¬ (pm 0.003206 0.00002).mem (-0.002724) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.ResultantForce
