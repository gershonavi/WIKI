import WikiPhysics.Basic

/-!
# Chord (aeronautics) (מיתר באווירונאוטיקה)

**No experimental axiom**: the chord, mean chords and aspect ratio are geometric
definitions; the numbers (a tapered wing, a light aircraft) are illustrative.

Checks for a linearly tapered half-wing `c(y) = c_r − k y` on `0 ≤ y ≤ h` (`h = b/2`):
* `half_area`: `∫₀ʰ c = c_r h − k h²/2`;
* `half_second_moment`: `∫₀ʰ c² = c_r² h − c_r k h² + k² h³/3`;
* `mac_formula`: with `k = c_r(1−λ)/h` (tip chord `λ c_r`) the mean aerodynamic chord
  `MAC = (2/S)∫₀^{b/2} c² dy`, `S = 2∫₀^{b/2} c dy`, equals `(2/3) c_r (1+λ+λ²)/(1+λ)`;
* `mac_example`: `c_r = 2 m`, `λ = 1/2`: `MAC = 14/9 m ≈ 1.556 m`;
* `rectangular`: for `λ = 1` the MAC is the chord itself;
* `aspect_ratio_example`: span 11.0 m, area 16.2 m²: `AR = b²/S ∈ (7.46, 7.48)`.
-/

namespace WikiPhysics.ChordAeronautics

theorem half_area (cr k h : ℝ) : ∫ y in (0:ℝ)..h, (cr - k * y) = cr * h - k * h ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp; ring

theorem half_second_moment (cr k h : ℝ) :
    ∫ y in (0:ℝ)..h, (cr - k * y) ^ 2 = cr ^ 2 * h - cr * k * h ^ 2 + k ^ 2 * h ^ 3 / 3 := by
  have e : (fun y : ℝ => (cr - k * y) ^ 2) = fun y => cr ^ 2 - (2 * cr * k) * y + k ^ 2 * y ^ 2 := by
    funext y; ring
  rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · simp; ring
  all_goals first
    | exact intervalIntegrable_const
    | exact ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    | exact ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)
    | exact (((continuous_const).sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    | exact ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)

theorem mac_formula (cr l h : ℝ) (hcr : cr ≠ 0) (hh : h ≠ 0) (hl : 1 + l ≠ 0) :
    2 / (2 * (cr * h - cr * (1 - l) / h * h ^ 2 / 2)) *
        (cr ^ 2 * h - cr * (cr * (1 - l) / h) * h ^ 2 + (cr * (1 - l) / h) ^ 2 * h ^ 3 / 3)
      = 2 / 3 * cr * (1 + l + l ^ 2) / (1 + l) := by
  have h2 : cr * h - cr * (1 - l) / h * h ^ 2 / 2 = cr * h * (1 + l) / 2 := by field_simp; ring
  rw [h2]
  field_simp
  ring

theorem mac_example : 2 / 3 * (2:ℝ) * (1 + 1 / 2 + (1 / 2) ^ 2) / (1 + 1 / 2) = 14 / 9 := by norm_num

theorem rectangular (cr : ℝ) : 2 / 3 * cr * (1 + 1 + 1 ^ 2) / (1 + 1) = cr := by ring

theorem aspect_ratio_example : (7.46:ℝ) < 11.0 ^ 2 / 16.2 ∧ (11.0:ℝ) ^ 2 / 16.2 < 7.48 := by
  constructor <;> norm_num

end WikiPhysics.ChordAeronautics
