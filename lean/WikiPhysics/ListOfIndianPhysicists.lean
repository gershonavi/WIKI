import WikiPhysics.Basic

/-!
# List of Indian physicists — Bose's counting and the Stefan–Boltzmann constant

* Experimental axiom: the Stefan–Boltzmann constant from total-radiation thermometry,
  σ = (5.66967 ± 0.00076) × 10⁻⁸ W m⁻² K⁻⁴ (Quinn & Martin, Phil. Trans. R. Soc. A 316, 85,
  1985); the bar is the stated uncertainty (134 ppm). The same measurement is used in
  `WikiPhysics.JamesDewar`; here it tests S. N. Bose's 1924 photon counting directly.
* Within: Bose's result σ = 2π⁵k⁴/(15h³c²), evaluated with bounds on π⁵.
* Excluded: the value from Wien's approximation, in which ∫x³e^{-x}dx = 6 replaces
  ∫x³/(eˣ − 1)dx = π⁴/15, i.e. σ · 90/π⁴ ≈ 5.239 × 10⁻⁸.
* Worked numbers: the Chandrasekhar mass 5.83/μₑ² M☉ for μₑ = 2, and the 1332 cm⁻¹ Raman
  line of diamond excited at 532 nm.
-/

namespace WikiPhysics.ListOfIndianPhysicists

/-- The Stefan–Boltzmann constant, W m⁻² K⁻⁴. -/
axiom sigmaSB : ℝ
axiom quinn_martin : (pm 5.66967e-8 0.00076e-8).mem sigmaSB

/-- 2k⁴/(15h³c²), the factor multiplying π⁵. -/
noncomputable def bigC : ℝ := 2 * (1.380649e-23) ^ 4 / (15 * (6.62607015e-34) ^ 3 * 299792458 ^ 2)

/-- Bose: σ = π⁵ · 2k⁴/(15h³c²). -/
noncomputable def sigmaBose : ℝ := Real.pi ^ 5 * bigC

theorem pi5_bounds : (3.141592 : ℝ) ^ 5 ≤ Real.pi ^ 5 ∧ Real.pi ^ 5 ≤ (3.141593 : ℝ) ^ 5 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  constructor
  · exact pow_le_pow_left₀ (by norm_num) hp1.le 5
  · exact pow_le_pow_left₀ Real.pi_pos.le hp2.le 5

theorem bose_within_error_bar : (pm 5.66967e-8 0.00076e-8).mem sigmaBose := by
  obtain ⟨h1, h2⟩ := pi5_bounds
  have hC : (0 : ℝ) < bigC := by unfold bigC; norm_num
  unfold sigmaBose
  constructor
  · change (5.66967e-8 : ℝ) - 0.00076e-8 ≤ Real.pi ^ 5 * bigC
    have : (3.141592 : ℝ) ^ 5 * bigC ≤ Real.pi ^ 5 * bigC := mul_le_mul_of_nonneg_right h1 hC.le
    have h3 : (5.66967e-8 : ℝ) - 0.00076e-8 ≤ (3.141592 : ℝ) ^ 5 * bigC := by unfold bigC; norm_num
    linarith
  · change Real.pi ^ 5 * bigC ≤ (5.66967e-8 : ℝ) + 0.00076e-8
    have : Real.pi ^ 5 * bigC ≤ (3.141593 : ℝ) ^ 5 * bigC := mul_le_mul_of_nonneg_right h2 hC.le
    have h3 : (3.141593 : ℝ) ^ 5 * bigC ≤ (5.66967e-8 : ℝ) + 0.00076e-8 := by unfold bigC; norm_num
    linarith

/-- Wien's approximation gives σ · 90/π⁴, below 5.25 × 10⁻⁸: excluded. -/
theorem wien_approximation_excluded : ¬ (pm 5.66967e-8 0.00076e-8).mem (5.25e-8 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- The Wien value 90 π C (since σ_Wien = 6 · 15/π⁴ · σ = 90 π C) is below 5.25 × 10⁻⁸. -/
theorem wien_value_below : 90 * Real.pi * bigC < 5.25e-8 := by
  have hp2 := Real.pi_lt_d6
  have hC : (0 : ℝ) < bigC := by unfold bigC; norm_num
  have : 90 * Real.pi * bigC < 90 * 3.141593 * bigC := by nlinarith
  have h3 : 90 * (3.141593 : ℝ) * bigC < 5.25e-8 := by unfold bigC; norm_num
  linarith

/-- Chandrasekhar mass for μₑ = 2: 5.83/4 = 1.4575 solar masses. -/
theorem chandrasekhar_mass : (5.83 : ℚ) / 2 ^ 2 = 1.4575 := by norm_num

/-- Raman line of diamond (1332 cm⁻¹) excited at 532 nm lies between 572.5 and 572.6 nm. -/
theorem diamond_raman : (572.5 : ℚ) < 1e7 / (1e7 / 532 - 1332) ∧ (1e7 : ℚ) / (1e7 / 532 - 1332) < 572.6 := by
  constructor <;> norm_num

end WikiPhysics.ListOfIndianPhysicists
