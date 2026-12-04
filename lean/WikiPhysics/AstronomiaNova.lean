import WikiPhysics.Basic

/-!
# Astronomia nova (Kepler, 1609)

* The auxiliary-circle construction: a point `(a(cos E − e), b sin E)` with `b² = a²(1 − e²)`
  is at distance `a(1 − e cos E)` from the focus — Kepler's "distance = 1 − e cos E" is exactly
  the ellipse.
* Kepler's equation as an area: sector of the auxiliary circle minus the triangle with the sun.
* The 0.43 % deviation from a circle (`1 − √(1 − e²) ≈ e²/2` for Mars, e ≈ 0.0926).
* Bisecting Tycho's solar eccentricity, and the third law for Mars.
-/

namespace WikiPhysics.AstronomiaNova
open WikiPhysics

/-- Distance from the focus `(a e, 0)` to the point `(a cos E, b sin E)`, written relative to the
centre: `(a(cos E − e))² + b² sin² E = (a(1 − e cos E))²` when `b² = a²(1 − e²)`. -/
theorem focal_distance (a e E : ℝ) :
    (a * (Real.cos E - e)) ^ 2 + a ^ 2 * (1 - e ^ 2) * Real.sin E ^ 2 =
      (a * (1 - e * Real.cos E)) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq E
  linear_combination (a ^ 2 * (1 - e ^ 2)) * h

/-- Kepler's equation as areas (auxiliary circle of radius 1, sun at distance `e` from the centre):
the area swept from perihelion, `(E − e sin E)/2`, is the circular sector `E/2` minus the
triangle `e sin E / 2`; dividing by the whole area `π` gives `M = E − e sin E` in units of the
full turn `2π`. -/
theorem kepler_area (E e : ℝ) : E / 2 - e * Real.sin E / 2 = (E - e * Real.sin E) / 2 := by ring

/-- Mars, e = 0.0926: the orbit's minor axis is shorter than the major by `1 − √(1 − e²)`,
between 0.428 % and 0.430 % (`≈ e²/2`). -/
theorem mars_squash :
    0.99570 < Real.sqrt (1 - 0.0926 ^ 2) ∧ Real.sqrt (1 - 0.0926 ^ 2) < (0.99572 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem mars_squash_approx : (0.00428 : ℝ) < 0.0926 ^ 2 / 2 ∧ (0.0926 : ℝ) ^ 2 / 2 < 0.00430 := by
  constructor <;> norm_num

/-- Bisection of the Earth's eccentricity: Tycho's 0.03584 halved is 0.01792 ≈ 0.018. -/
theorem earth_bisected : (0.03584 : ℝ) / 2 = 0.01792 := by norm_num

/-- Kepler's third law for Mars: a = 1.5237 AU, T = 1.8808 yr: a³/T² within 0.1 % of 1. -/
theorem mars_third_law : 0.999 < (1.5237 : ℝ) ^ 3 / 1.8808 ^ 2 ∧
    (1.5237 : ℝ) ^ 3 / 1.8808 ^ 2 < 1.001 := by
  constructor <;> norm_num

/-- Eight arcminutes in radians: `8/60 · π/180 ≈ 0.00233` rad — about the angle subtended by
a 1 m stick at 430 m. -/
theorem eight_minutes : 0.00232 < 8 / 60 * (Real.pi / 180) ∧ 8 / 60 * (Real.pi / 180) < 0.00233 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> linarith

end WikiPhysics.AstronomiaNova
