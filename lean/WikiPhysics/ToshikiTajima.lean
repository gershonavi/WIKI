import WikiPhysics.Basic

/-!
# Toshiki Tajima — the wake rings at the plasma frequency

* Experimental axiom: modulation frequency of the proton bunch in AWAKE at n = 2.190 × 10¹⁴ cm⁻³,
  133 ± 2 GHz (AWAKE Collaboration, Phys. Rev. Lett. 122, 054802 (2019)). The same experiment's highest-density
  point is used in John M. Dawson's file; here we use the lowest-density point.
* Theory: the Tajima–Dawson wake is driven resonantly at ω_p = √(n e²/(ε₀ m_e)), f_p = 132.87 GHz — inside.
* Excluded: a wake frequency scaling linearly with density from the top point (238 × 2.190/6.994 ≈ 74.5 GHz).
* Worked numbers: the wave-breaking field at 10¹⁸ cm⁻³ (96 GV/m), the critical density at 800 nm,
  the Tajima–Dawson energy 2(n_c/n) m c² = 1.78 GeV.
-/

namespace WikiPhysics.ToshikiTajima

axiom fmod : ℝ
axiom fmod_measured : (pm 133e9 2e9).mem fmod

/-- ω_p² = n e²/(ε₀ m_e) for n = 2.190 × 10²⁰ m⁻³. -/
theorem omega_sq : (6.9697e23 : ℝ) < 2.190e20 * 1.602176634e-19 ^ 2 / (8.8541878188e-12 * 9.1093837139e-31) ∧
    2.190e20 * 1.602176634e-19 ^ 2 / (8.8541878188e-12 * 9.1093837139e-31) < (6.9700e23 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem sqrt_bounds : (8.3484e11 : ℝ) ^ 2 < 6.9697e23 ∧ (6.9700e23 : ℝ) < 8.3487e11 ^ 2 := by
  constructor <;> norm_num

/-- With ω ∈ (8.3484 × 10¹¹, 8.3487 × 10¹¹), f = ω/2π lies in the bar. -/
theorem plasma_frequency_within_error_bar (ω : ℝ) (h1 : 8.3484e11 < ω) (h2 : ω < 8.3487e11) :
    (pm 133e9 2e9).mem (ω / (2 * Real.pi)) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have hp : 0 < 2 * Real.pi := by positivity
  constructor
  · change (133e9:ℝ) - 2e9 ≤ _; rw [le_div_iff₀ hp]; nlinarith
  · change _ ≤ (133e9:ℝ) + 2e9; rw [div_le_iff₀ hp]; nlinarith

theorem linear_scaling_excluded : ¬ (pm 133e9 2e9).mem (238e9 * 2.190 / 6.994) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Wave-breaking field m c ω_p/e at 10²⁴ m⁻³ with ω_p ∈ (5.6414 × 10¹³, 5.6415 × 10¹³): ≈ 96.16 GV/m. -/
theorem wave_breaking (ω : ℝ) (h1 : 5.6414e13 < ω) (h2 : ω < 5.6415e13) :
    96.1e9 < 9.1093837139e-31 * 299792458 * ω / 1.602176634e-19 ∧
    9.1093837139e-31 * 299792458 * ω / 1.602176634e-19 < (96.2e9 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Tajima–Dawson: γ ≈ 2 n_c/n with n_c = 1741.96 × 10¹⁸ and n = 10¹⁸: 3483.9 × 0.511 MeV ≈ 1.78 GeV. -/
theorem tajima_dawson : (1.780 : ℝ) < 2 * 1741.96 * 0.51099895 / 1000 ∧ (2 * 1741.96 * 0.51099895 / 1000 : ℝ) < 1.781 := by
  constructor <;> norm_num

end WikiPhysics.ToshikiTajima
