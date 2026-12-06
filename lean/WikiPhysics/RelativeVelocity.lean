import WikiPhysics.Basic

/-!
# Relative velocity — worked numbers

Speeds in the relativistic examples are in units of c.
-/

namespace WikiPhysics.RelativeVelocity

/-- Boat crossing a river: 4 m/s across, 3 m/s current → 5 m/s. -/
theorem boat_speed : Real.sqrt (4 ^ 2 + 3 ^ 2) = 5 := by
  rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Two ships: relative position (20 - 10 t, -10 t) km. The squared distance is
200 (t - 1)² + 200, so the closest approach is √200 ≈ 14.1 km at t = 1 h. -/
theorem closest_approach (t : ℝ) :
    (20 - 10 * t) ^ 2 + (-10 * t) ^ 2 = 200 * (t - 1) ^ 2 + 200 := by ring

theorem closest_approach_min (t : ℝ) : (200 : ℝ) ≤ (20 - 10 * t) ^ 2 + (-10 * t) ^ 2 := by
  nlinarith [sq_nonneg (t - 1)]

/-- Head-on ships at ±0.6 c: relative speed 1.2 / 1.36 = 15/17 ≈ 0.882 c. -/
theorem head_on : (0.6 - (-0.6) : ℝ) / (1 - (-0.6) * 0.6) = 15 / 17 := by norm_num

/-- Rapidity check: artanh 0.6 = ln 2, so the sum is ln 4 and tanh(ln 4) = (16-1)/(16+1). -/
theorem rapidity_check : ((4 : ℝ) ^ 2 - 1) / (4 ^ 2 + 1) = 15 / 17 := by norm_num

/-- Parallel motion: 1 - w² = (1 - a²)(1 - b²)/(1 - ab)² for w = (b - a)/(1 - ab). -/
theorem parallel_gamma_identity (a b : ℝ) (h : 1 - a * b ≠ 0) :
    1 - ((b - a) / (1 - a * b)) ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) / (1 - a * b) ^ 2 := by
  rw [div_pow, eq_div_iff (pow_ne_zero 2 h), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  ring

/-- Perpendicular motion: A along x at 0.6 c (γ = 1.25), B along y at 0.8 c (γ = 5/3).
v_{B|A} = (-0.6, 0.64), v_{A|B} = (0.36, -0.8): equal speeds² 0.7696. -/
theorem perpendicular_speeds :
    (0.8 : ℝ) / 1.25 = 0.64 ∧ (0.6 : ℝ) / (5 / 3) = 0.36 ∧
    (-0.6 : ℝ) ^ 2 + 0.64 ^ 2 = 0.7696 ∧ (0.36 : ℝ) ^ 2 + (-0.8) ^ 2 = 0.7696 ∧
    1 - (1 - (0.6 : ℝ) ^ 2) * (1 - 0.8 ^ 2) = 0.7696 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- …but v_{B|A} ≠ -v_{A|B}: the two vectors differ by the Wigner rotation, with
cos θ = 0.728 / 0.7696 = 35/37 = (γ_A + γ_B)/(1 + γ_A γ_B). -/
theorem not_opposite : ((-0.6 : ℝ), (0.64 : ℝ)) ≠ (-0.36, 0.8) := by
  intro h; have := congrArg Prod.fst h; norm_num at this

theorem wigner_cos : ((-0.6 : ℝ) * (-0.36) + 0.64 * 0.8) / 0.7696 = 35 / 37 ∧
    ((5 / 4 : ℝ) + 5 / 3) / (1 + 5 / 4 * (5 / 3)) = 35 / 37 := by
  constructor <;> norm_num

/-- Fresnel drag coefficient from relativistic velocity addition, water n = 1.333. -/
theorem fresnel_coefficient : (0.437 : ℝ) < 1 - 1 / 1.333 ^ 2 ∧ 1 - 1 / 1.333 ^ 2 < (0.438 : ℝ) := by
  constructor <;> norm_num

/-- Michelson & Morley (1886): measured drag coefficient for moving water. -/
axiom drag : ℝ
axiom drag_measured : (pm 0.434 0.02).mem drag

theorem fresnel_within_error_bar : (pm 0.434 0.02).mem (1 - 1 / 1.333 ^ 2) := by
  constructor <;> norm_num

/-- Galilean addition (light dragged fully, coefficient 1) is excluded. -/
theorem galilean_excluded : ¬ (pm 0.434 0.02).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- A stationary ether (no drag, coefficient 0) is excluded. -/
theorem no_drag_excluded : ¬ (pm 0.434 0.02).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.RelativeVelocity
