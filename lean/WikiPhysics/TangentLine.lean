import WikiPhysics.Basic

/-!
# Tangent — משיק

* No experimental axiom: algebraic and calculus statements, and worked numbers.
* `secant_slope`, `deriv_sq`: slope of the secant of x² is 2a + h, and the derivative is 2a.
* `parabola_minus_tangent`, `cubic_minus_tangent`: the double root at the point of contact.
* `circle_tangent`: every other point of x₀x + y₀y = r² lies outside the circle.
* `corner`: |x| has no derivative at 0. `parabola_focus`: the isosceles triangle behind the parabolic mirror.
* `horizon`: distance to the horizon with the assumed values R = 6371 km and eye height 1.7 m (no refraction).
-/

namespace WikiPhysics.TangentLine

noncomputable section

theorem secant_slope (a h : ℝ) (hh : h ≠ 0) : ((a + h) ^ 2 - a ^ 2) / h = 2 * a + h := by
  rw [div_eq_iff hh]; ring

theorem deriv_sq (a : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
  simpa using hasDerivAt_pow 2 a

theorem parabola_minus_tangent (a x : ℝ) : x ^ 2 - (2 * a * x - a ^ 2) = (x - a) ^ 2 := by ring

theorem cubic_minus_tangent (x : ℝ) : x ^ 3 = (x - 1) ^ 2 * (x + 2) + (3 * x - 2) := by ring

theorem discriminant (m : ℝ) : m ^ 2 - 4 * (m - 1) = (m - 2) ^ 2 := by ring

theorem circle_tangent (x y x0 y0 r : ℝ) (h1 : x0 * x + y0 * y = r ^ 2) (h2 : x0 ^ 2 + y0 ^ 2 = r ^ 2) :
    x ^ 2 + y ^ 2 = r ^ 2 + ((x - x0) ^ 2 + (y - y0) ^ 2) := by
  linear_combination 2 * h1 - h2

theorem circle_example : (3 : ℝ) * 7 + 4 * 1 = 25 ∧ (7 : ℝ) ^ 2 + 1 ^ 2 = 25 + ((7 - 3) ^ 2 + (1 - 4) ^ 2) := by
  constructor <;> norm_num

theorem horizon (d : ℝ) (hd : 0 < d) (h : d ^ 2 = 2 * 6371000 * 1.7 + 1.7 ^ 2) : 4654 < d ∧ d < 4655 := by
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

theorem sqrt_estimate (s : ℝ) (hs : 0 < s) (h : s ^ 2 = 4.1) : (2.0248 : ℝ) < s ∧ s < (2.025 : ℝ) := by
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

theorem newton : (1 / 2 : ℝ) * (1 + 2 / 1) = 3 / 2 ∧ (1 / 2 : ℝ) * (3 / 2 + 2 / (3 / 2)) = 17 / 12 ∧
    (1 / 2 : ℝ) * (17 / 12 + 2 / (17 / 12)) = 577 / 408 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem ellipse_point : (3 : ℝ) ^ 2 / 25 + (8 / 3) ^ 2 / (100 / 9) = 1 ∧ (3 : ℝ) + 2 * (8 / 3) = 25 / 3 := by
  constructor <;> norm_num

theorem folium_point : (3 / 2 : ℝ) ^ 3 + (3 / 2) ^ 3 = 3 * (3 / 2) * (3 / 2) ∧
    3 * (3 / 2 : ℝ) ^ 2 - 3 * (3 / 2) = 9 / 4 := by
  constructor <;> norm_num

theorem limacon_lowest (a x y : ℝ) :
    (x ^ 2 + y ^ 2 - 2 * a * x) ^ 2 - a ^ 2 * (x ^ 2 + y ^ 2)
      = a ^ 2 * (3 * x ^ 2 - y ^ 2) + (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 - 4 * a * x) := by ring

theorem corner : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := not_differentiableAt_abs_zero

theorem tangent_plane (x y : ℝ) : x ^ 2 + y ^ 2 - (2 * x + 4 * y - 5) = (x - 1) ^ 2 + (y - 2) ^ 2 := by ring

theorem parabola_focus (a f : ℝ) (hf : f ≠ 0) :
    a ^ 2 + (a ^ 2 / (4 * f) - f) ^ 2 = (f + a ^ 2 / (4 * f)) ^ 2 := by
  have h : a ^ 2 / (4 * f) * f = a ^ 2 / 4 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by simpa using hf) (by norm_num)]; ring
  linear_combination (-4) * h

end

end WikiPhysics.TangentLine
