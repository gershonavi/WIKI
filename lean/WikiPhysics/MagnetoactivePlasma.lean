import Mathlib

/-!
# Magnetoactive plasma — cold-plasma R and L waves

No experimental axiom: algebra of the cutoffs and the article's ionospheric
example (f_p = 9 MHz, f_c = 1.4 MHz), plus Faraday-rotation arithmetic.
-/

namespace WikiPhysics.MagnetoactivePlasma

/-- R-wave cutoff `ω_R = (ω_c + √(ω_c² + 4ω_p²))/2` solves `ω(ω - ω_c) = ω_p²`. -/
theorem R_cutoff (ωc ωp s : ℝ) (hs : s ^ 2 = ωc ^ 2 + 4 * ωp ^ 2) :
    ((ωc + s) / 2) * ((ωc + s) / 2 - ωc) = ωp ^ 2 := by
  linear_combination (1/4) * hs

/-- L-wave cutoff `ω_L = (-ω_c + √(ω_c² + 4ω_p²))/2` solves `ω(ω + ω_c) = ω_p²`. -/
theorem L_cutoff (ωc ωp s : ℝ) (hs : s ^ 2 = ωc ^ 2 + 4 * ωp ^ 2) :
    ((-ωc + s) / 2) * ((-ωc + s) / 2 + ωc) = ωp ^ 2 := by
  linear_combination (1/4) * hs

/-- The two cutoffs differ by exactly the cyclotron frequency. -/
theorem cutoff_gap (ωc s : ℝ) : (ωc + s) / 2 - (-ωc + s) / 2 = ωc := by ring

/-- Ionosphere: √(1.4² + 4·9²) = √325.96 ∈ (18.054, 18.055) MHz. -/
theorem s_bounds : (18.054:ℝ) < Real.sqrt ((14/10) ^ 2 + 4 * 9 ^ 2) ∧
    Real.sqrt ((14/10) ^ 2 + 4 * 9 ^ 2) < 18.055 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Hence f_R ∈ (9.72, 9.73) MHz and f_L ∈ (8.32, 8.33) MHz. -/
theorem ionosphere_cutoffs :
    (9.72:ℝ) < (14/10 + Real.sqrt ((14/10) ^ 2 + 4 * 9 ^ 2)) / 2 ∧
    (14/10 + Real.sqrt ((14/10) ^ 2 + 4 * 9 ^ 2)) / 2 < 9.73 ∧
    (8.32:ℝ) < (-(14/10) + Real.sqrt ((14/10) ^ 2 + 4 * 9 ^ 2)) / 2 ∧
    (-(14/10) + Real.sqrt ((14/10) ^ 2 + 4 * 9 ^ 2)) / 2 < 8.33 := by
  obtain ⟨h1, h2⟩ := s_bounds
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Faraday rotation `θ = RM λ²` with RM = 2.63e-13 · 5e12 = 1.315 rad/m²:
at λ = 3 m, θ = 11.835 rad; at λ = 0.2 m, θ = 0.0526 rad. -/
theorem faraday : (263 / 10 ^ 15 : ℝ) * (5 * 10 ^ 12) * 3 ^ 2 = 11835 / 1000 ∧
    (263 / 10 ^ 15 : ℝ) * (5 * 10 ^ 12) * (2 / 10) ^ 2 = 526 / 10000 := by
  constructor <;> norm_num

end WikiPhysics.MagnetoactivePlasma
