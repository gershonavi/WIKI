import Mathlib

/-!
# Torus — טורוס

* `implicit`: the parametrised point satisfies (√(x²+y²) − R)² + z² = r² with √(x²+y²) = R + r cos v; `quartic`: the equation of degree 4.
* `area`, `total_curvature`: ∫ 2π(R + r cos v) r dv = 4π²Rr and ∫ cos v dv = 0 over a period.
* `willmore`: q²/√(q²−1) ≥ 2 for q > 1, with equality at q² = 2.
* `euler_square`, `K7`, `seven_colours`: Euler characteristic 0, the counts 7 − 21 + 14, and E ≤ 3F.
* `same_torus`: for τ = (3+i)/10, −1/τ + 3 = i; `clifford`: the squared radius of the Clifford torus is 2.
* `sums_of_squares`: 3, 6 and 7 are not of the form m² + n²; `euler_T3`; `iter_field`, `villarceau`: arithmetic of the examples.

Pure mathematics, so no experimental axiom; the dimensions and the field of ITER are design values, quoted.
**Not proved here:** Gauss–Bonnet, the Willmore conjecture for general tori, the non-existence of a smooth flat torus in ℝ³, the fundamental group.
-/

namespace WikiPhysics.TorusMain

noncomputable section

open Real

theorem radius (R r u v : ℝ) :
    ((R + r * cos v) * cos u) ^ 2 + ((R + r * cos v) * sin u) ^ 2 = (R + r * cos v) ^ 2 := by
  linear_combination (R + r * cos v) ^ 2 * sin_sq_add_cos_sq u

theorem implicit (R r v : ℝ) : ((R + r * cos v) - R) ^ 2 + (r * sin v) ^ 2 = r ^ 2 := by
  linear_combination r ^ 2 * sin_sq_add_cos_sq v

theorem quartic (R r s z : ℝ) (h : (s - R) ^ 2 + z ^ 2 = r ^ 2) :
    (s ^ 2 + z ^ 2 + R ^ 2 - r ^ 2) ^ 2 = 4 * R ^ 2 * s ^ 2 := by
  have h1 : s ^ 2 + z ^ 2 + R ^ 2 - r ^ 2 = 2 * R * s := by linear_combination h
  rw [h1]; ring

theorem total_curvature : ∫ v in (0 : ℝ)..(2 * π), cos v = 0 := by
  rw [integral_cos]; simp

theorem integral_const_add_cos (A B : ℝ) : ∫ v in (0 : ℝ)..(2 * π), (A + B * cos v) = 2 * π * A := by
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul continuous_cos).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, total_curvature]
  simp only [smul_eq_mul]; ring

theorem area (R r : ℝ) : ∫ v in (0 : ℝ)..(2 * π), (2 * π * r * R + 2 * π * r ^ 2 * cos v) = 4 * π ^ 2 * R * r := by
  rw [integral_const_add_cos]; ring

theorem willmore (q : ℝ) (h : 1 < q) : 2 ≤ q ^ 2 / √(q ^ 2 - 1) := by
  have h1 : 0 < q ^ 2 - 1 := by nlinarith
  rw [le_div_iff₀ (sqrt_pos.mpr h1)]
  have h2 : √(q ^ 2 - 1) ^ 2 = q ^ 2 - 1 := sq_sqrt h1.le
  nlinarith [sq_nonneg (√(q ^ 2 - 1) - 1)]

theorem willmore_equality (q : ℝ) (h : q ^ 2 = 2) : q ^ 2 / √(q ^ 2 - 1) = 2 := by
  rw [h]; norm_num

theorem euler_square : (1 : ℤ) - 2 + 1 = 0 := by norm_num

theorem K7 : Nat.choose 7 2 = 21 ∧ (7 : ℤ) - 21 + 14 = 0 := by
  constructor
  · decide
  · norm_num

theorem seven_colours (V E F : ℤ) (h : V - E + F = 0) (h3 : 3 * V ≤ 2 * E) : E ≤ 3 * F := by omega

theorem same_torus : -1 / ((3 + Complex.I) / 10) + 3 = Complex.I := by
  have h : (3 + Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : -1 / ((3 + Complex.I) / 10) = -3 + Complex.I := by
    rw [div_eq_iff (div_ne_zero h (by norm_num))]
    linear_combination (-1 / 10 : ℂ) * Complex.I_sq
  rw [h2]; ring

theorem clifford (u v : ℝ) : cos u ^ 2 + sin u ^ 2 + cos v ^ 2 + sin v ^ 2 = 2 := by
  linear_combination sin_sq_add_cos_sq u + sin_sq_add_cos_sq v

theorem sums_of_squares : ∀ m ∈ Finset.range 3, ∀ n ∈ Finset.range 3,
    m ^ 2 + n ^ 2 ≠ 3 ∧ m ^ 2 + n ^ 2 ≠ 6 ∧ m ^ 2 + n ^ 2 ≠ 7 := by decide

theorem euler_T3 : (Nat.choose 3 0 : ℤ) - Nat.choose 3 1 + Nat.choose 3 2 - Nat.choose 3 3 = 0 := by decide

theorem iter_field : |5.3 * 6.2 / 4.2 - (7.82 : ℝ)| < 0.01 ∧ |5.3 * 6.2 / 8.2 - (4.0 : ℝ)| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

/-- R = 2, r = 1: the circle with centre (0,1,0) and radius 2 in the plane through the y-axis tilted by 30° lies on the torus -/
theorem villarceau (t k : ℝ) (hk : k ^ 2 = 3) :
    (k * cos t) ^ 2 + (1 + 2 * sin t) ^ 2 = (2 + sin t) ^ 2 ∧ ((2 + sin t) - 2) ^ 2 + (cos t) ^ 2 = 1 ^ 2 := by
  constructor
  · linear_combination cos t ^ 2 * hk + 3 * sin_sq_add_cos_sq t
  · linear_combination sin_sq_add_cos_sq t

end

end WikiPhysics.TorusMain
