import WikiPhysics.Basic

/-!
# Relativistic Doppler effect — worked numbers

β = v/c; a positive β means source and receiver recede from each other.
-/

namespace WikiPhysics.RelativisticDoppler

/-- Receding at β = 0.6: f_r/f_s = √((1-β)/(1+β)) = √(0.4/1.6) = 1/2. -/
theorem recede_06 : Real.sqrt ((1 - 0.6) / (1 + 0.6)) = 1 / 2 := by
  rw [show ((1 : ℝ) - 0.6) / (1 + 0.6) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The same factor from the time-dilation derivation: (1-β)·γ = 0.4 · 1.25 = 1/2. -/
theorem recede_06_gamma : (1 - 0.6 : ℝ) * (1 / Real.sqrt (1 - 0.6 ^ 2)) = 1 / 2 := by
  rw [show (1 : ℝ) - 0.6 ^ 2 = 0.8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The two classical answers (moving source 1/1.6, moving receiver 0.4) have
geometric mean 1/2 — the relativistic factor. -/
theorem geometric_mean : (1 / 1.6 : ℝ) * 0.4 = (1 / 2) ^ 2 := by norm_num

/-- The general statement: (1/(1+β))·(1-β) = (1-β)/(1+β), the square of the relativistic factor. -/
theorem geometric_mean_general (b : ℝ) (h : 1 + b ≠ 0) :
    (1 / (1 + b)) * (1 - b) = (1 - b) / (1 + b) := by
  rw [one_div, inv_mul_eq_div]

/-- Redshift z = 2 from a pure Doppler shift needs β = 0.8: √(1.8/0.2) = 3 = 1 + z. -/
theorem z_two : Real.sqrt ((1 + 0.8) / (1 - 0.8)) = 3 := by
  rw [show ((1 : ℝ) + 0.8) / (1 - 0.8) = 3 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Eq. 6 and Eq. 7 agree through the aberration formula:
1 + β cos θ_r = (1 - β²)/(1 - β cos θ_s) when cos θ_r = (cos θ_s - β)/(1 - β cos θ_s). -/
theorem aberration_consistency (b x : ℝ) (h : 1 - b * x ≠ 0) :
    1 + b * ((x - b) / (1 - b * x)) = (1 - b ^ 2) / (1 - b * x) := by
  rw [eq_div_iff h, add_mul, mul_assoc, div_mul_cancel₀ _ h]
  ring

/-- Ives–Stilwell line: the mean of the two Doppler-shifted lines moves by λβ²/2;
for λ = 4861 Å and β = 0.005 that is 0.0608 Å, while the first-order shift is ±24.3 Å. -/
theorem ives_stilwell : (4861 : ℝ) * 0.005 ^ 2 / 2 = 0.0607625 ∧ (4861 : ℝ) * 0.005 = 24.305 := by
  constructor <;> norm_num

/-- Observer at 0.89 c in a field of 570 nm stars: ahead 570·√(0.11/1.89) ∈ (137, 138) nm. -/
theorem ahead_089 : (137 : ℝ) < 570 * Real.sqrt (0.11 / 1.89) ∧ 570 * Real.sqrt (0.11 / 1.89) < (138 : ℝ) := by
  constructor
  · have : (137 / 570 : ℝ) < Real.sqrt (0.11 / 1.89) := Real.lt_sqrt (by norm_num) |>.mpr (by norm_num)
    linarith
  · have : Real.sqrt (0.11 / 1.89) < (138 / 570 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith

/-- Hasselkamp et al. (1979): coefficient of the second-order (transverse) term. -/
axiom tde_coefficient : ℝ
axiom tde_coefficient_measured : (pm 0.52 0.03).mem tde_coefficient

/-- Special relativity: f_r = f_s/γ ≈ f_s (1 - β²/2), coefficient 1/2. -/
theorem sr_within_error_bar : (pm 0.52 0.03).mem (1 / 2) := by constructor <;> norm_num

/-- Classical Doppler has no transverse shift (coefficient 0): excluded. -/
theorem classical_excluded : ¬ (pm 0.52 0.03).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- A full γ² factor (coefficient 1) is excluded too. -/
theorem gamma_squared_excluded : ¬ (pm 0.52 0.03).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.RelativisticDoppler
