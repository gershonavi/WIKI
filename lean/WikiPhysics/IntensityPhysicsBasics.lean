import Mathlib

/-!
# Intensity (physics) — עוצמה (פיזיקה)

* `energy_flow`: u·(A v Δt)/(A Δt) = u v.
* `inverse_square`: the ratio of two intensities is (r₁/r₂)².
* `solar_intensity`: 3.828·10²⁶/(4π·(1.495978707·10¹¹)²) lies between 1361.1 and 1361.2 W/m².
* `solar_within_error_bar`: agreement with the measured total solar irradiance (axiom 1361.0 W/m², OUR bar ±1) within 1.5.
  The nominal solar power is itself derived from such measurements, so this is a consistency check, not an independent test.
* `solar_field`: E₀² = 2I/(ε₀c) lies between 1012² and 1014².
* `interference`: 2(1 + cos δ) = 4 cos²(δ/2).
* `hearing`, `lamp`, `laser_pointer`: the remaining numbers.
* `mean_cos_sq`: the average of cos² over a period is 1/2.
* `line_source`: P'·ℓ/(2πr·ℓ) = P'/(2πr).
* `lens`, `loudspeaker`, `electron_beam`, `wind`: the added worked examples.
-/

namespace WikiPhysics.IntensityPhysicsBasics

noncomputable section

theorem energy_flow (u A v t : ℝ) (hA : A ≠ 0) (ht : t ≠ 0) : u * (A * v * t) / (A * t) = u * v := by
  first | (field_simp; done) | (field_simp; ring)

theorem inverse_square (P r₁ r₂ : ℝ) (hP : P ≠ 0) (h1 : r₁ ≠ 0) (h2 : r₂ ≠ 0) :
    (P / (4 * Real.pi * r₂ ^ 2)) / (P / (4 * Real.pi * r₁ ^ 2)) = (r₁ / r₂) ^ 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

def solar : ℝ := 3.828e26 / (4 * Real.pi * 1.495978707e11 ^ 2)

theorem solar_intensity : 1361.1 < solar ∧ solar < 1361.2 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have p0 := Real.pi_pos
  unfold solar
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

axiom measuredTSI : ℝ
axiom measuredTSI_bar : |measuredTSI - 1361.0| ≤ 1

theorem solar_within_error_bar : |solar - measuredTSI| ≤ 1.5 := by
  have h := abs_le.mp measuredTSI_bar
  obtain ⟨h1, h2⟩ := solar_intensity
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem solar_field :
    (1012 : ℝ) ^ 2 < 2 * 1361 / (8.8541878e-12 * 299792458) ∧
      2 * 1361 / (8.8541878e-12 * 299792458) < (1014 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem interference (δ : ℝ) : 2 * (1 + Real.cos δ) = 4 * Real.cos (δ / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (δ / 2)
  have h3 : 2 * (δ / 2) = δ := by ring
  rw [h3] at h1
  linarith

theorem hearing :
    (9.6e-13 : ℝ) < (2e-5) ^ 2 / 413 ∧ ((2e-5 : ℝ)) ^ 2 / 413 < 9.7e-13 := by
  constructor <;> norm_num

theorem lamp : (1.19 : ℝ) < 60 / (4 * Real.pi * 2 ^ 2) ∧ 60 / (4 * Real.pi * 2 ^ 2) < 1.20 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem laser_pointer :
    (636 : ℝ) < 2 * 1e-3 / (Real.pi * 1e-3 ^ 2) ∧ 2 * 1e-3 / (Real.pi * 1e-3 ^ 2) < 637 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem mars : (586 : ℝ) < 1361 / 1.524 ^ 2 + 0.1 ∧ (1361 : ℝ) / 1.524 ^ 2 < 587 := by norm_num

theorem mean_cos_sq : 1 / (2 * Real.pi) * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2) = 1 / 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_cos_sq, Real.sin_two_pi, Real.sin_zero]
  simp only [mul_zero, sub_zero, zero_add]
  first | (field_simp; done) | (field_simp; ring)

theorem line_source (P r l : ℝ) (hl : l ≠ 0) : P * l / (2 * Real.pi * r * l) = P / (2 * Real.pi * r) :=
  mul_div_mul_right P (2 * Real.pi * r) hl

theorem lens : (2890 : ℝ) < (0.1 / (0.2 * 0.0093)) ^ 2 ∧ ((0.1 : ℝ) / (0.2 * 0.0093)) ^ 2 < 2891 := by
  constructor <;> norm_num

theorem loudspeaker : (8.8e-3 : ℝ) < 1 / (4 * Real.pi * 9) ∧ 1 / (4 * Real.pi * 9) < (8.9e-3 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem electron_beam : (2.5e14 : ℝ) < 2e-4 / (Real.pi * 0.5e-9 ^ 2) ∧ 2e-4 / (Real.pi * 0.5e-9 ^ 2) < (2.6e14 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem wind : (1 : ℝ) / 2 * 1.2 * 10 ^ 3 = 600 := by norm_num

end

end WikiPhysics.IntensityPhysicsBasics
