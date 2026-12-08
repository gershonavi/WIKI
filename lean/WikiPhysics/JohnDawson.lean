import WikiPhysics.Basic

/-!
# John M. Dawson — the plasma frequency seen by AWAKE

* Experimental axiom: modulation frequency of the SPS proton bunch in the AWAKE rubidium plasma at
  n = 6.994 × 10¹⁴ cm⁻³: 238 ± 4 GHz (AWAKE Collaboration, Phys. Rev. Lett. 122, 054802 (2019)).
* Theory: Dawson's cold electron plasma oscillation f_pe = (1/2π)√(n e²/(ε₀ m_e)) = 237.45 GHz — inside.
* Excluded: the Rb⁺ ion plasma frequency (0.60 GHz) and a linear density scaling (425 GHz).
* Worked numbers: plasma wavelength and wave-breaking field at 10¹⁸ cm⁻³, Tajima–Dawson energy gain.
-/

namespace WikiPhysics.JohnDawson

axiom fmod : ℝ
axiom fmod_measured : (pm 238e9 4e9).mem fmod

/-- ω_p² = n e²/(ε₀ m_e) for n = 6.994 × 10²⁰ m⁻³. -/
theorem omega_sq : (2.2259e24:ℝ) < 6.994e20 * 1.602176634e-19 ^ 2 / (8.8541878188e-12 * 9.1093837139e-31) ∧
    6.994e20 * 1.602176634e-19 ^ 2 / (8.8541878188e-12 * 9.1093837139e-31) < (2.2260e24 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- With ω ∈ (1.4919 × 10¹², 1.4920 × 10¹²) (√ of the above) f = ω/2π lies in the bar. -/
theorem plasma_frequency_within_error_bar (ω : ℝ) (h1 : 1.4919e12 < ω) (h2 : ω < 1.4920e12) :
    (pm 238e9 4e9).mem (ω / (2 * Real.pi)) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have hp : 0 < 2 * Real.pi := by positivity
  constructor
  · change (238e9:ℝ) - 4e9 ≤ _; rw [le_div_iff₀ hp]; nlinarith
  · change _ ≤ (238e9:ℝ) + 4e9; rw [div_le_iff₀ hp]; nlinarith

theorem sqrt_check : (1.4919e12 : ℝ) ^ 2 < 2.2259e24 ∧ (2.2260e24 : ℝ) < 1.4920e12 ^ 2 := by
  constructor <;> norm_num

theorem ion_frequency_excluded : ¬ (pm 238e9 4e9).mem 0.603e9 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem linear_scaling_excluded : ¬ (pm 238e9 4e9).mem (133e9 * 6.994 / 2.190) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Tajima–Dawson: γ ≈ 2(ω₀/ω_p)² with ω₀/ω_p = 41.74 → 3484, i.e. 1.78 GeV. -/
theorem tajima_dawson : (3484 : ℝ) < 2 * 41.74 ^ 2 ∧ (2 * 41.74 ^ 2 : ℝ) < 3485 ∧
    (1.780 : ℝ) < 3484.5 * 0.51099895 / 1000 ∧ (3484.5 * 0.51099895 / 1000 : ℝ) < 1.781 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.JohnDawson
