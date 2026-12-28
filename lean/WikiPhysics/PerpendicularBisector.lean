import Mathlib

/-!
# Perpendicular bisector — אנך אמצעי

* `equidistant_iff`: in coordinates PA² = PB² is equivalent to the linear equation of the bisector.
* `equidistant_iff_perp`: the same in any real inner product space: ‖x − a‖ = ‖x − b‖ written with y = x − (a+b)/2 and d = (b−a)/2: iff y is orthogonal to d.
* `circumcenter`: equidistance from A, B and from B, C gives equidistance from A, C.
* `triangle_13_14_15`, `worked_line`, `chord_radius`, `voronoi_vertex`: the numbers of the article.
* `bisector_inside`: (a/2) tan C = 2 a S/(a² + b² − c²) with S = ab sin C/2 and a² + b² − c² = 2ab cos C.

Pure geometry; no experimental axiom. **Not checked:** the straightedge-and-compass construction, the three-reflections theorem, other geometries.
-/

namespace WikiPhysics.PerpendicularBisector

theorem equidistant_iff (x y x1 y1 x2 y2 : ℝ) :
    (x - x1) ^ 2 + (y - y1) ^ 2 = (x - x2) ^ 2 + (y - y2) ^ 2 ↔
      2 * (x2 - x1) * x + 2 * (y2 - y1) * y = x2 ^ 2 + y2 ^ 2 - x1 ^ 2 - y1 ^ 2 := by
  constructor <;> intro h <;> linear_combination h

theorem equidistant_iff_perp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d y : E) :
    ‖y - d‖ = ‖y + d‖ ↔ inner ℝ y d = 0 := by
  have h1 := norm_sub_sq_real y d
  have h2 := norm_add_sq_real y d
  constructor
  · intro h
    rw [h] at h1
    linarith
  · intro h
    have h3 : ‖y - d‖ ^ 2 = ‖y + d‖ ^ 2 := by rw [h1, h2, h]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3

theorem circumcenter (OA OB OC : ℝ) (h1 : OA = OB) (h2 : OB = OC) : OA = OC := h1.trans h2

theorem worked_line (x y : ℝ) : (x - 1) ^ 2 + (y - 2) ^ 2 = (x - 5) ^ 2 + (y - 4) ^ 2 ↔ y = 9 - 2 * x := by
  constructor <;> intro h
  · linear_combination (1 / 4 : ℝ) * h
  · linear_combination (4 : ℝ) * h

theorem triangle_13_14_15 : (7 : ℚ) ^ 2 + 4.125 ^ 2 = 8.125 ^ 2 ∧ (7 - 14 : ℚ) ^ 2 + 4.125 ^ 2 = 8.125 ^ 2 ∧
    (7 - 5 : ℚ) ^ 2 + (4.125 - 12) ^ 2 = 8.125 ^ 2 ∧ (13 * 14 * 15 / (4 * 84) : ℚ) = 8.125 := by norm_num

theorem bisector_inside (a b c s k S : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0) (hS : S = 1 / 2 * a * b * s)
    (hc : a ^ 2 + b ^ 2 - c ^ 2 = 2 * a * b * k) : a / 2 * (s / k) = 2 * a * S / (a ^ 2 + b ^ 2 - c ^ 2) := by
  rw [hc, hS]
  first | (field_simp; done) | (field_simp; ring1)

theorem inside_numbers : (2 * 15 * 84 / (15 ^ 2 + 14 ^ 2 - 13 ^ 2) : ℚ) = 10 ∧ (2 * 14 * 84 / (15 ^ 2 + 14 ^ 2 - 13 ^ 2) : ℚ) = 28 / 3 ∧
    |(2 * 13 * 84 / (15 ^ 2 + 13 ^ 2 - 14 ^ 2) : ℚ) - 11.03| < 0.001 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem chord_radius (R : ℝ) (h : R ^ 2 = 12 ^ 2 + (R - 8) ^ 2) : R = 13 := by linarith [h, sq_nonneg R, (by ring : (R - 8) ^ 2 = R ^ 2 - 16 * R + 64)]

theorem voronoi_vertex : (2 : ℚ) ^ 2 + 1 ^ 2 = 5 ∧ (2 - 4 : ℚ) ^ 2 + 1 ^ 2 = 5 ∧ (2 : ℚ) ^ 2 + (1 - 2) ^ 2 = 5 := by norm_num

end WikiPhysics.PerpendicularBisector
