import Mathlib

/-!
# Divergence theorem — משפט גאוס

Checks of the worked examples; the general theorem itself is in Mathlib for boxes
(`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`) and is not re-proved here.

* `one_dim`: the one-dimensional case on x³: ∫ 3x² = b³ − a³.
* `cube_volume_side`, `cube_face`: for F = (xy, yz, zx) on [0,1]³ the volume side is 3·∫₀¹ t dt = 3/2, and each of the
  three non-zero faces gives 1/2.
* `ball_volume_side`, `ball_surface_side`: for F = (x³, y³, z³) on a ball of radius R both sides equal 12πR⁵/5.
* `cube_flux_density`: flux / volume for a cube of side h centred at (1,1,1) is 9 + 3h²/4.
* `point_charge_divergence`: ∂ₓ(x r⁻³) + … = 0, in the algebraic form 3/r³ − 3(x²+y²+z²)/r⁵ = 0.
* `point_charge_flux`: (1/R²)·4πR² = 4π.
* `sphere_volume`, `tetrahedron`, `charged_ball`, `archimedes`: the remaining numbers.

No experimental axiom: the statement is mathematical.
-/

namespace WikiPhysics.DivergenceTheoremExamples

noncomputable section

open intervalIntegral

theorem one_dim (a b : ℝ) : ∫ x in a..b, 3 * x ^ 2 = b ^ 3 - a ^ 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

theorem cube_face : ∫ t in (0:ℝ)..1, t = 1 / 2 := by
  rw [integral_id]; norm_num

theorem cube_volume_side :
    (∫ t in (0:ℝ)..1, t) + (∫ t in (0:ℝ)..1, t) + (∫ t in (0:ℝ)..1, t) = 3 / 2 := by
  rw [cube_face]; norm_num

theorem ball_volume_side (R : ℝ) :
    ∫ r in (0:ℝ)..R, 12 * Real.pi * r ^ 4 = 12 * Real.pi / 5 * R ^ 5 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

theorem ball_surface_side (R : ℝ) :
    3 * R ^ 5 * (2 * Real.pi) * (∫ u in (-1:ℝ)..1, u ^ 4) = 12 * Real.pi / 5 * R ^ 5 := by
  rw [integral_pow]
  push_cast
  ring

theorem cube_flux_density (h : ℝ) (hh : h ≠ 0) :
    3 * ((1 + h / 2) ^ 3 - (1 - h / 2) ^ 3) * h ^ 2 / h ^ 3 = 9 + 3 * h ^ 2 / 4 := by
  rw [div_eq_iff (pow_ne_zero 3 hh)]
  ring

theorem point_charge_divergence (x y z r : ℝ) (hr : 0 < r) (h : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    (1 / r ^ 3 - 3 * x ^ 2 / r ^ 5) + (1 / r ^ 3 - 3 * y ^ 2 / r ^ 5) + (1 / r ^ 3 - 3 * z ^ 2 / r ^ 5) = 0 := by
  have hr' : r ≠ 0 := hr.ne'
  have e : (1 / r ^ 3 - 3 * x ^ 2 / r ^ 5) + (1 / r ^ 3 - 3 * y ^ 2 / r ^ 5) + (1 / r ^ 3 - 3 * z ^ 2 / r ^ 5)
      = 3 / r ^ 3 - 3 * (x ^ 2 + y ^ 2 + z ^ 2) / r ^ 5 := by ring
  have e2 : 3 * r ^ 2 / r ^ 5 = 3 / r ^ 3 := by
    rw [div_eq_div_iff (pow_ne_zero 5 hr') (pow_ne_zero 3 hr')]
    ring
  rw [e, ← h, e2, sub_self]

theorem point_charge_flux (R : ℝ) (hR : R ≠ 0) :
    1 / R ^ 2 * (4 * Real.pi * R ^ 2) = 4 * Real.pi := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  rw [one_div, mul_comm (4 * Real.pi) (R ^ 2), ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

theorem sphere_volume (R : ℝ) : 1 / 3 * (R * (4 * Real.pi * R ^ 2)) = 4 / 3 * Real.pi * R ^ 3 := by
  ring

/-- volume of the corner tetrahedron: a·(b × c)/6 for the three unit vectors -/
theorem tetrahedron :
    (Matrix.det !![(1:ℝ), 0, 0; 0, 1, 0; 0, 0, 1]) / 6 = 1 / 6 := by
  first | (simp [Matrix.det_fin_three]; done) | (rw [Matrix.det_fin_three]; norm_num)

/-- field of a uniformly charged ball, Q = 1 nC, R = 0.1 m, k = 8.98755·10⁹ -/
theorem charged_ball :
    (898 : ℝ) < 8.98755e9 * 1e-9 / 0.1 ^ 2 ∧ 8.98755e9 * 1e-9 / 0.1 ^ 2 < (899 : ℝ) ∧
      |8.98755e9 * 1e-9 * 0.05 / 0.1 ^ 3 - 449.4| < (0.1 : ℝ) ∧
      |8.98755e9 * 1e-9 / 0.2 ^ 2 - 224.7| < (0.1 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem archimedes : (1000 : ℝ) * 9.81 * 0.001 = 9.81 := by norm_num

end

end WikiPhysics.DivergenceTheoremExamples
