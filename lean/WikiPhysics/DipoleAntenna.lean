import WikiPhysics.Basic

/-!
# Dipole antenna — אנטנת דיפול

* `radiation_resistance`: 2⟨P⟩/I² with ⟨P⟩ = μ₀ω²I²ℓ²/(12πc), ω = 2πc/λ, gives (2π/3) μ₀c (ℓ/λ)².
* `sphere_average`: ∫₋₁¹ (1 − u²) du / 2 = 2/3 (with u = cos θ), so D = 3/2.
* `pattern_sum`: 1/(1+x) + 1/(1−x) = 2/(1 − x²), the step to the half-wave pattern.
* `folded`: factor 4; `efficiency`, `mismatch`, `friis`, `lengths`: numbers.
* `half_wave_numbers`: from the value 1.2188 of the pattern integral (computed numerically, NOT proved): 73.1 Ω and 1.641.

No experimental axiom: the article derives idealised values (thin wire in empty space). **Not checked:** the pattern integral, the reactance, the 143/f rule (empirical).
-/

namespace WikiPhysics.DipoleAntenna

noncomputable section

theorem radiation_resistance (mu c0 I l lam w : ℝ) (hI : I ≠ 0) (hc : c0 ≠ 0) (hl : lam ≠ 0) (hw : w = 2 * Real.pi * c0 / lam) :
    2 * (mu * w ^ 2 * I ^ 2 * l ^ 2 / (12 * Real.pi * c0)) / I ^ 2 = 2 * Real.pi / 3 * (mu * c0) * (l / lam) ^ 2 := by
  have hp := Real.pi_ne_zero
  rw [hw]
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

theorem sphere_average : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2)) / 2 = 2 / 3 := by
  rw [intervalIntegral.integral_sub (by simp) (by simp), integral_pow]
  simp; norm_num

theorem pattern_sum (x : ℝ) (h1 : 1 + x ≠ 0) (h2 : 1 - x ≠ 0) : 1 / (1 + x) + 1 / (1 - x) = 2 / (1 - x ^ 2) := by
  rw [div_add_div _ _ h1 h2, show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
  congr 1; ring

theorem folded (I R R' : ℝ) (hI : I ≠ 0) (h : 1 / 2 * (I / 2) ^ 2 * R' = 1 / 2 * I ^ 2 * R) : R' = 4 * R := by
  have h1 : I ^ 2 * (R' - 4 * R) = 0 := by linear_combination 8 * h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 (pow_ne_zero 2 hI)
  · linarith

theorem efficiency : (0.17 : ℝ) < 0.22 / 1.22 ∧ (0.22 / 1.22 : ℝ) < 0.19 := by constructor <;> norm_num

theorem mismatch : (0.034 : ℝ) < ((73 - 50) / (73 + 50)) ^ 2 ∧ (((73 - 50) / (73 + 50)) ^ 2 : ℝ) < 0.036 := by constructor <;> norm_num

theorem half_wave_numbers : |376.730 / (2 * Real.pi) * 1.2188 - (73.08 : ℝ)| < 0.02 ∧ |(2 / 1.2188 : ℝ) - 1.641| < 0.001 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 2 * Real.pi := by linarith
  constructor
  · rw [abs_lt]
    constructor
    · have : (73.061 : ℝ) < 376.730 / (2 * Real.pi) * 1.2188 := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; linarith
      linarith
    · have : 376.730 / (2 * Real.pi) * 1.2188 < (73.099 : ℝ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; linarith
      linarith
  · rw [abs_lt]; constructor <;> norm_num

theorem lengths : (143 / 100 : ℚ) = 1.43 ∧ |(143 / 2450 : ℚ) - 0.058| < 0.001 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem friis : |0.1 * 1.641 ^ 2 * (0.1224 / 125.66) ^ 2 - (2.55e-7 : ℝ)| < 1e-9 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.DipoleAntenna
