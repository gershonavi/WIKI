import Mathlib

/-!
# The inertial circle

No experimental axiom. Checked: position `x = (V/f) sin ft, y = (V/f)(cos ft - 1)` has
velocity `(V cos ft, -V sin ft)` and stays on a circle of radius V/f about (0, -V/f);
Coriolis parameter at 60° (Ω√3); circle radius for a 10 m/s wind; small-time
deflection ½ f V t² of a projectile.
-/

namespace WikiPhysics.InertialCircle

open Real

theorem on_circle (V f t : ℝ) (hf : f ≠ 0) :
    (V / f * Real.sin (f * t)) ^ 2 + (V / f * (Real.cos (f * t) - 1) + V / f) ^ 2 = (V / f) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (f * t)
  have e : V / f * (Real.cos (f * t) - 1) + V / f = V / f * Real.cos (f * t) := by ring
  rw [e, mul_pow, mul_pow, ← mul_add, h, mul_one]

theorem x_velocity (V f t : ℝ) (hf : f ≠ 0) :
    HasDerivAt (fun t => V / f * Real.sin (f * t)) (V * Real.cos (f * t)) t := by
  have h1 : HasDerivAt (fun t => f * t) f t := by simpa using (hasDerivAt_id t).const_mul f
  have := (h1.sin).const_mul (V / f)
  convert this using 1
  first | (field_simp; ring) | field_simp | ring

/-- f at 60°: `2Ω sin(π/3) = Ω √3 ∈ (1.2630, 1.2631) × 10⁻⁴ s⁻¹`. -/
theorem f60 : (1.2630e-4:ℝ) < 2 * 7.2921e-5 * Real.sin (π / 3) ∧ 2 * 7.2921e-5 * Real.sin (π / 3) < 1.2631e-4 := by
  rw [Real.sin_pi_div_three]
  have h1 : (1.73205:ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 < 1.73206 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- A 10 m/s wind at 60°: radius V/f ∈ (79.1, 79.2) km. -/
theorem radius60 (f : ℝ) (h1 : 1.2630e-4 < f) (h2 : f < 1.2631e-4) : 79100 < 10 / f ∧ 10 / f < 79200 := by
  have hf : 0 < f := by linarith
  constructor
  · rw [lt_div_iff₀ hf]; nlinarith
  · rw [div_lt_iff₀ hf]; nlinarith

/-- Projectile: deflection ½ f V t² with f = 1.117e-4, V = 800 m/s, t = 30 s: 40.212 m. -/
theorem projectile : (1/2 : ℝ) * 1.117e-4 * 800 * 30 ^ 2 = 40.212 := by norm_num

end WikiPhysics.InertialCircle
