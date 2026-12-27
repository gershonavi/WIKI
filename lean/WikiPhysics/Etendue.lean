import Mathlib

/-!
# Etendue — אטנדו

* `free_space_symmetric`: the exchange symmetry of dA₁cosθ₁·dA₂cosθ₂/r².
* `refraction_conserves`: Snell's law and its differential give n₁²cosθ₁ sinθ₁dθ₁ = n₂²cosθ₂ sinθ₂dθ₂.
* `cone_integral`: d/dα (sin²α) = 2 sinα cosα, so G = πn²A sin²α.
* `ray_matrices_det`: free propagation and a thin lens have determinant 1, and so has their product.
* `concentration_bound`: C = n² sin²β/sin²α ≤ n²/sin²α.
* `sun_concentration`: (AU/R)² is between 46 230 and 46 245.
* `sun_flux`: concentration to the limit reproduces σT⁴ for T = 5772 K.
* `gaussian_mode`: πw²·π(λ/(πw))² = λ²; `fibre_modes`: 2G/λ² = V²/2; `fibre_coupling`: 0.15 %.

One experimental axiom: the total solar irradiance 1360.8 ± 0.5 W/m² (Kopp & Lean 2011, published bar,
value from memory). `irradiance_within_error_bar` compares it with σT⁴(R/AU)², T = 5772 K (IAU nominal value,
which was itself chosen from the measured irradiance, so this is a consistency check, not an independent test).
-/

namespace WikiPhysics.Etendue

noncomputable section

open Real

theorem free_space_symmetric (A1 A2 c1 c2 r : ℝ) :
    A1 * c1 * (A2 * c2 / r ^ 2) = A2 * c2 * (A1 * c1 / r ^ 2) := by ring

theorem refraction_conserves (n1 n2 s1 s2 c1 c2 d1 d2 : ℝ)
    (snell : n1 * s1 = n2 * s2) (dsnell : n1 * c1 * d1 = n2 * c2 * d2) :
    n1 ^ 2 * c1 * (s1 * d1) = n2 ^ 2 * c2 * (s2 * d2) := by
  calc n1 ^ 2 * c1 * (s1 * d1) = (n1 * s1) * (n1 * c1 * d1) := by ring
    _ = (n2 * s2) * (n2 * c2 * d2) := by rw [snell, dsnell]
    _ = n2 ^ 2 * c2 * (s2 * d2) := by ring

theorem cone_integral (a : ℝ) :
    HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.cos a * Real.sin a) a := by
  have h := (Real.hasDerivAt_sin a).mul (Real.hasDerivAt_sin a)
  have e : (fun t => Real.sin t ^ 2) = fun t => Real.sin t * Real.sin t := by funext t; ring
  have e2 : 2 * Real.cos a * Real.sin a = Real.cos a * Real.sin a + Real.sin a * Real.cos a := by ring
  rw [e, e2]
  exact h

theorem ray_matrices_det (d f : ℝ) :
    (1 * 1 - d * 0 = (1 : ℝ)) ∧ (1 * 1 - 0 * (-1 / f) = (1 : ℝ)) ∧
      (1 * (1 + d * (-1 / f)) - d * (-1 / f) = (1 : ℝ)) := by
  refine ⟨by ring, by ring, by ring⟩

theorem concentration_bound (n b a : ℝ) (ha : 0 < Real.sin a) :
    n ^ 2 * Real.sin b ^ 2 / Real.sin a ^ 2 ≤ n ^ 2 / Real.sin a ^ 2 := by
  have h : Real.sin b ^ 2 ≤ 1 := Real.sin_sq_le_one b
  have h2 : n ^ 2 * Real.sin b ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg n]
  have h3 : (0 : ℝ) < Real.sin a ^ 2 := by positivity
  rw [div_le_div_iff₀ h3 h3]
  exact mul_le_mul_of_nonneg_right h2 h3.le

theorem sun_concentration :
    (46230 : ℝ) < (149597870.7 / 695700) ^ 2 ∧ ((149597870.7 : ℝ) / 695700) ^ 2 < 46245 := by
  constructor <;> norm_num

theorem sun_flux :
    (6.29e7 : ℝ) < 1361 * (149597870.7 / 695700) ^ 2 ∧
      1361 * (149597870.7 / 695700) ^ 2 < (6.30e7 : ℝ) ∧
      (6.29e7 : ℝ) < 5.670374e-8 * 5772 ^ 4 ∧ (5.670374e-8 : ℝ) * 5772 ^ 4 < 6.30e7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem gaussian_mode (w l : ℝ) (hw : w ≠ 0) :
    π * w ^ 2 * (π * (l / (π * w)) ^ 2) = l ^ 2 := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem fibre_modes (a na l : ℝ) :
    2 * (π * (π * a ^ 2) * na ^ 2) / l ^ 2 = (2 * π * a * na / l) ^ 2 / 2 := by
  ring

theorem fibre_coupling :
    (0.0015 : ℝ) < π * 0.1 ^ 2 * 0.22 ^ 2 ∧ π * 0.1 ^ 2 * 0.22 ^ 2 < (0.00153 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- total solar irradiance at 1 AU in W/m² -/
axiom tsi : ℝ
/-- 1360.8 ± 0.5 W/m² -/
axiom tsi_bar : |tsi - 1360.8| ≤ 0.5

theorem irradiance_within_error_bar :
    |5.670374e-8 * 5772 ^ 4 * (695700 / 149597870.7) ^ 2 - (1360.8 : ℝ)| ≤ 0.5 := by
  rw [abs_le]; constructor <;> norm_num

/-- a passive system cannot make the sun 1 % brighter: 1.01·σT⁴ is more than the measured maximum -/
theorem brighter_image_excluded :
    tsi * (149597870.7 / 695700) ^ 2 < 1.01 * (5.670374e-8 * 5772 ^ 4) := by
  have h := abs_le.mp tsi_bar
  have u : tsi ≤ 1361.3 := by linarith [h.2]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (by norm_num)) ?_
  norm_num

end

end WikiPhysics.Etendue
