import Mathlib

/-!
# Unit circle — מעגל היחידה

No experimental axiom: geometry.

* `on_circle`, `rotate`: the point of angle α + β, from the point of angle β (Mathlib addition formulas); `closed_under_product`: the product of
  two points of the circle, read as complex numbers, is again on the circle.
* `angle_45`, `angle_60`, `angle_15`: special values. `squeeze`: sin θ < θ < tan θ for 0 < θ < π/2.
* `parametrisation`, `slope_recovers`: the rational parametrisation and its inverse; `triples`: all Pythagorean identities (m²−n²)² + (2mn)² = (m²+n²)².
* `triple_angle`, `trisection_no_rational_root`: 8x³ − 6x − 1 has no rational root (checked as an integer equation for the possible p/q with q | 8, p | 1).
* `cube_roots`, `two_waves`, `doubling`: sum of the three cube roots of unity, |1 + e^{2πi/3}| = 1 in components, side doubling of polygons.
-/

namespace WikiPhysics.UnitCircleBasics

noncomputable section

theorem on_circle (t : ℝ) : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t

theorem rotate (a b : ℝ) : Real.cos (a + b) = Real.cos a * Real.cos b - Real.sin a * Real.sin b ∧
    Real.sin (a + b) = Real.sin a * Real.cos b + Real.cos a * Real.sin b := ⟨Real.cos_add a b, Real.sin_add a b⟩

theorem closed_under_product (x y u v : ℝ) (h1 : x ^ 2 + y ^ 2 = 1) (h2 : u ^ 2 + v ^ 2 = 1) : (x * u - y * v) ^ 2 + (x * v + y * u) ^ 2 = 1 := by
  have : (x * u - y * v) ^ 2 + (x * v + y * u) ^ 2 = (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by ring
  rw [this, h1, h2]; norm_num

theorem angle_45 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
theorem angle_60 : Real.cos (Real.pi / 3) = 1 / 2 ∧ Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := ⟨Real.cos_pi_div_three, Real.sin_pi_div_three⟩

theorem angle_15 : Real.cos (Real.pi / 4 - Real.pi / 6) = Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 2 / 2 * (1 / 2) := by
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]

theorem squeeze (t : ℝ) (h0 : 0 < t) (h1 : t < Real.pi / 2) : Real.sin t < t ∧ t < Real.tan t := ⟨Real.sin_lt h0, Real.lt_tan h0 h1⟩

theorem parametrisation (t : ℝ) : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

theorem slope_recovers (x y t : ℝ) (hx : x + 1 ≠ 0) (h : x ^ 2 + y ^ 2 = 1) (ht : y = t * (x + 1)) : x * (1 + t ^ 2) = 1 - t ^ 2 := by
  have k : (x + 1) * (x * (1 + t ^ 2) - (1 - t ^ 2)) = 0 := by
    rw [ht] at h
    linear_combination h
  have := (mul_eq_zero.mp k).resolve_left hx
  linarith

theorem triples (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by ring

theorem examples : ((1 : ℝ) - (1 / 2) ^ 2) / (1 + (1 / 2) ^ 2) = 3 / 5 ∧ ((1 : ℝ) - (2 / 3) ^ 2) / (1 + (2 / 3) ^ 2) = 5 / 13 := by constructor <;> norm_num

theorem triple_angle (t : ℝ) : Real.cos (3 * t) = 4 * Real.cos t ^ 3 - 3 * Real.cos t := Real.cos_three_mul t

theorem trisection_no_rational_root : ∀ q ∈ ({1, -1, 1 / 2, -1 / 2, 1 / 4, -1 / 4, 1 / 8, -1 / 8} : Finset ℚ), 8 * q ^ 3 - 6 * q - 1 ≠ 0 := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem cube_roots : (1 : ℝ) + (-1 / 2) + (-1 / 2) = 0 ∧ (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  constructor
  · norm_num
  · have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith

theorem two_waves : ((1 : ℝ) + -1 / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- the half side s/2, the distance d of the side from the centre, and the new side w -/
theorem doubling (s d w : ℝ) (h1 : (s / 2) ^ 2 + d ^ 2 = 1) (h2 : w ^ 2 = (s / 2) ^ 2 + (1 - d) ^ 2) : w ^ 2 = 2 - 2 * d ∧ (2 * d) ^ 2 = 4 - s ^ 2 := by
  constructor <;> nlinarith

theorem equator : 1660 < 2 * Real.pi / 24 * 6378 ∧ 2 * Real.pi / 24 * 6378 < 1670 := by
  constructor <;> nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]

end

end WikiPhysics.UnitCircleBasics
