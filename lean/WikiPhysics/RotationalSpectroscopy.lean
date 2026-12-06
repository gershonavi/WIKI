import WikiPhysics.Basic

/-!
# Rotational spectroscopy — worked numbers (carbon monoxide, ¹²C¹⁶O)

Rotational constant B₀ = 57 635.968 MHz, centrifugal distortion D = 0.1835 MHz.
Line positions ν(J+1 ← J) = 2B(J+1) − 4D(J+1)³.
-/

namespace WikiPhysics.RotationalSpectroscopy

def B : ℝ := 57635.968   -- MHz
def D : ℝ := 0.1835      -- MHz

/-- Rigid-rotor lines are equally spaced by 2B. -/
theorem rigid_spacing (J : ℝ) : 2 * B * (J + 2) - 2 * B * (J + 1) = 2 * B := by ring

/-- Energy levels F(J) = BJ(J+1) − DJ²(J+1)²: F(J+1) − F(J) = 2B(J+1) − 4D(J+1)³. -/
theorem line_formula (b d J : ℝ) :
    (b * (J + 1) * (J + 2) - d * (J + 1) ^ 2 * (J + 2) ^ 2) - (b * J * (J + 1) - d * J ^ 2 * (J + 1) ^ 2) =
    2 * b * (J + 1) - 4 * d * (J + 1) ^ 3 := by ring

/-- J = 1 ← 0: 2B − 4D = 115 271.202 MHz. -/
theorem line_10 : 2 * B - 4 * D = 115271.202 := by unfold B D; norm_num

/-- J = 2 ← 1: 4B − 32D = 230 538.000 MHz. -/
theorem line_21 : 4 * B - 32 * D = 230538 := by unfold B D; norm_num

/-- Peak of the thermal population, J_max = √(kT/2hcB) − ½: at 300 K, kT/hc = 208.5 cm⁻¹ and
B = 1.9225 cm⁻¹, so kT/(2hcB) ∈ (54.2, 54.3) and √ of it ∈ (7.36, 7.37): J ≈ 7. -/
theorem jmax_300 : (54.2 : ℝ) < 208.5 / (2 * 1.9225) ∧ (208.5 : ℝ) / (2 * 1.9225) < 54.3 ∧
    (7.36 : ℝ) < Real.sqrt 54.2 ∧ Real.sqrt (54.3 : ℝ) < 7.37 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Harmonic estimate of D: 4B³/ω̃² with B = 1.9225 cm⁻¹, ω̃ = 2169.8 cm⁻¹: ≈ 6.04e-6 cm⁻¹,
compared with the fitted 6.12e-6 cm⁻¹ (1.3 % low — anharmonicity). -/
theorem D_harmonic : (6.03e-6 : ℝ) < 4 * 1.9225 ^ 3 / 2169.8 ^ 2 ∧ 4 * 1.9225 ^ 3 / 2169.8 ^ 2 < (6.05e-6 : ℝ) := by
  constructor <;> norm_num

/-- Measured frequency of the CO J = 2 → 1 line (MHz), the standard radio-astronomy line. -/
axiom nu21 : ℝ
axiom nu21_measured : (pm 230538.000 0.010).mem nu21

/-- With centrifugal distortion, the prediction from B and D lies inside the error bar. -/
theorem distortion_within_error_bar : (pm 230538.000 0.010).mem (4 * B - 32 * D) := by
  rw [line_21]; constructor <;> norm_num

/-- The pure rigid rotor (D = 0), 4B = 230 543.872 MHz, is excluded by 5.9 MHz. -/
theorem rigid_rotor_excluded : ¬ (pm 230538.000 0.010).mem (4 * B) := by
  unfold B; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.RotationalSpectroscopy
