import WikiPhysics.Basic

/-!
# מרחב וזמן מוחלטים (Absolute space and time)

* Galilean boosts: velocity changes by a constant, acceleration does not change.
  So Newton's second law is the same in every inertial frame, and no mechanical
  experiment can find "absolute rest" — but acceleration and rotation are absolute.
* Relativity of simultaneity: under a Lorentz boost, events simultaneous in one frame
  (Δt = 0, Δx ≠ 0) are not simultaneous in the other.
* Evidence of absolute rotation: the centrifugal-to-gravity ratio at the equator,
  q = ω²R/g ≈ 1/289, and Newton's flattening for a uniform fluid Earth, 5q/4 ≈ 1/230.
-/

namespace WikiPhysics.AbsoluteSpace
open WikiPhysics

/-- Galilean boost of a trajectory: `x'(t) = x(t) − v t`. Its velocity is `x'(t) − v`. -/
theorem boost_velocity (x : ℝ → ℝ) (u v t : ℝ) (hx : HasDerivAt x u t) :
    HasDerivAt (fun s => x s - v * s) (u - v) t := by
  simpa using hx.sub ((hasDerivAt_id t).const_mul v)

/-- The boosted velocity `u(t) − v` has the same derivative as `u(t)`:
acceleration is the same in all inertial frames. -/
theorem boost_acceleration (u : ℝ → ℝ) (a v t : ℝ) (hu : HasDerivAt u a t) :
    HasDerivAt (fun s => u s - v) a t := by
  simpa using hu.sub_const v

/-- Galilean time `t' = t`: simultaneous events stay simultaneous. -/
theorem galilean_simultaneity (t₁ t₂ : ℝ) (h : t₁ = t₂) : t₁ - t₂ = 0 := by
  rw [h, sub_self]

/-- Lorentz: `Δt' = γ (Δt − v Δx / c²)`. With `Δt = 0`, `v ≠ 0`, `Δx ≠ 0`: `Δt' ≠ 0`. -/
theorem simultaneity_relative (γ v Δx c : ℝ) (hγ : γ ≠ 0) (hv : v ≠ 0) (hx : Δx ≠ 0)
    (hc : c ≠ 0) : γ * (0 - v * Δx / c ^ 2) ≠ 0 := by
  have h1 : v * Δx / c ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero hv hx) (pow_ne_zero 2 hc)
  rw [zero_sub]
  exact mul_ne_zero hγ (neg_ne_zero.mpr h1)

/-- Rotating bucket: the surface `z = k r²` with `k = ω²/(2g)` has slope `2 k r = ω² r / g`,
which is the ratio of the centrifugal to the gravitational acceleration at radius `r`. -/
theorem bucket_slope (k r : ℝ) : HasDerivAt (fun x => k * x ^ 2) (k * (2 * r)) r := by
  convert (hasDerivAt_pow 2 r).const_mul k using 1
  norm_num

/-- Two spheres on a rope: tension `T = m ω² r`; doubling the spin quadruples the tension. -/
theorem rope_tension_quadruples (m ω r : ℝ) : m * (2 * ω) ^ 2 * r = 4 * (m * ω ^ 2 * r) := by
  ring

/-- Earth: sidereal day 86164 s, equatorial radius 6.378137 × 10⁶ m, g = 9.780 m/s².
`q = ω² R / g` lies between 1/295 and 1/285 (≈ 1/289). -/
theorem earth_q : 1 / 295 < (2 * Real.pi / 86164) ^ 2 * 6.378137e6 / 9.780 ∧
    (2 * Real.pi / 86164) ^ 2 * 6.378137e6 / 9.780 < 1 / 285 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have e : (2 * Real.pi / 86164) ^ 2 * 6.378137e6 / 9.780 =
      Real.pi ^ 2 * (4 * 6.378137e6 / (86164 ^ 2 * 9.780)) := by ring
  have lo : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hi : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
  rw [e]
  constructor <;> nlinarith

/-- Newton's prediction for a uniform rotating fluid Earth: flattening `f = 5q/4 ≈ 1/230`. -/
theorem newton_flattening : 1 / 232 < 5 / 4 * ((2 * Real.pi / 86164) ^ 2 * 6.378137e6 / 9.780) ∧
    5 / 4 * ((2 * Real.pi / 86164) ^ 2 * 6.378137e6 / 9.780) < 1 / 228 := by
  obtain ⟨a, b⟩ := earth_q
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have e : (2 * Real.pi / 86164) ^ 2 * 6.378137e6 / 9.780 =
      Real.pi ^ 2 * (4 * 6.378137e6 / (86164 ^ 2 * 9.780)) := by ring
  have lo : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hi : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
  rw [e]
  constructor <;> nlinarith

/-- Measured flattening of the Earth (WGS 84 reference value 1/298.257 223 563; the
geoid fit is good to better than 10⁻⁶). -/
axiom flattening : ℝ
axiom flattening_bar : (pm (1 / 298.257) 1e-6).mem flattening

/-- Newton's uniform-density value lies outside the measured bar: the Earth is denser
toward its centre (Clairaut, 1743). -/
theorem uniform_earth_outside_error_bar : ¬ (pm (1 / 298.257) 1e-6).mem (1 / 230) := by
  intro h
  have := h.2
  norm_num [pm] at this

end WikiPhysics.AbsoluteSpace
