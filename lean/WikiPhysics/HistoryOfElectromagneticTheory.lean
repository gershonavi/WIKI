import WikiPhysics.Basic

/-!
# History of electromagnetic theory — the inverse-square law, Maxwell's c and Thomson's e/m

* Experimental axiom: deviation from Coulomb's inverse-square law, F ∝ 1/r^(2+δ),
  δ = (2.7 ± 3.1) × 10⁻¹⁶ (Williams, Faller & Hill 1971, charged concentric shells).
* Coulomb's law (δ = 0) lies inside the bar; Aepinus's 1/r law (δ = −1) is excluded, and so is any δ
  at Cavendish's 1773 limit of 1/50.
* Worked numbers: c = 1/√(μ₀ε₀); the crossed-field e/m example; the Faraday disc EMF ½BωR²;
  line losses P²R/V² at 110 and 220 kV.
-/

namespace WikiPhysics.HistoryOfElectromagneticTheory

axiom delta : ℝ
axiom delta_measured : (pm 2.7e-16 3.1e-16).mem delta

theorem coulomb_within_error_bar : (pm 2.7e-16 3.1e-16).mem (0 : ℝ) := by
  constructor <;> norm_num

theorem aepinus_excluded : ¬ (pm 2.7e-16 3.1e-16).mem (-1 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem cavendish_size_excluded : ¬ (pm 2.7e-16 3.1e-16).mem (1 / 50 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- The measured |δ| is below 6·10⁻¹⁶, an improvement on Cavendish's 1/50 by more than 3·10¹³. -/
theorem improvement : |delta| < 6e-16 ∧ (1 / 50 : ℝ) / 6e-16 > 3e13 := by
  obtain ⟨h1, h2⟩ := delta_measured
  change (2.7e-16:ℝ) - 3.1e-16 ≤ delta at h1
  change delta ≤ (2.7e-16:ℝ) + 3.1e-16 at h2
  refine ⟨?_, by norm_num⟩
  rw [abs_lt]; constructor <;> linarith

/-- c = 1/√(μ₀ε₀) with μ₀ε₀ = 1.25663706212e-6 · 8.8541878128e-12: between 2.99792e8 and 2.99793e8 m/s. -/
theorem maxwell_c : (2.99792e8 : ℝ) < 1 / Real.sqrt (1.25663706212e-6 * 8.8541878128e-12) ∧
    1 / Real.sqrt (1.25663706212e-6 * 8.8541878128e-12) < (2.99793e8 : ℝ) := by
  have s1 : (1 / 2.99793e8 : ℝ) < Real.sqrt (1.25663706212e-6 * 8.8541878128e-12) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have s2 : Real.sqrt (1.25663706212e-6 * 8.8541878128e-12) < (1 / 2.99792e8 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < Real.sqrt (1.25663706212e-6 * 8.8541878128e-12) := by
    apply Real.sqrt_pos.2; norm_num
  constructor
  · rw [lt_div_iff₀ hp]
    have := mul_lt_mul_of_pos_left s2 (show (0:ℝ) < 2.99792e8 by norm_num)
    norm_num at this ⊢; linarith
  · rw [div_lt_iff₀ hp]
    have := mul_lt_mul_of_pos_left s1 (show (0:ℝ) < 2.99793e8 by norm_num)
    norm_num at this ⊢; linarith

/-- Thomson: the deflection ½(e/m)E(L/v)² for v = E/B = 3·10⁷ m/s is 3.66–3.67 mm, and inverting it
returns e/m. -/
theorem thomson : (3.66e-3 : ℝ) < 1 / 2 * 1.7588e11 * 1.5e4 * (0.05 / (1.5e4 / 5e-4)) ^ 2 ∧
    (1 / 2 * 1.7588e11 * 1.5e4 * (0.05 / (1.5e4 / 5e-4)) ^ 2 : ℝ) < 3.67e-3 ∧
    2 * (1 / 2 * 1.7588e11 * 1.5e4 * (0.05 / (1.5e4 / 5e-4)) ^ 2) * 1.5e4 / ((5e-4) ^ 2 * 0.05 ^ 2)
      = (1.7588e11 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Faraday disc: ½ · 0.1 T · 2π·10 s⁻¹ · (0.1 m)² is between 0.0314 and 0.0315 V. -/
theorem faraday_disc : (0.0314 : ℝ) < 1 / 2 * 0.1 * (2 * Real.pi * 10) * 0.1 ^ 2 ∧
    1 / 2 * 0.1 * (2 * Real.pi * 10) * 0.1 ^ 2 < (0.0315 : ℝ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

/-- Line losses: (10 MW / V)² · 5 Ω at 110 kV and 220 kV; doubling V divides the loss by 4. -/
theorem transmission : (41000 : ℝ) < (1e7 / 1.1e5) ^ 2 * 5 ∧ (1e7 / 1.1e5 : ℝ) ^ 2 * 5 < 41500 ∧
    (1e7 / 1.1e5 : ℝ) ^ 2 * 5 = 4 * ((1e7 / 2.2e5) ^ 2 * 5) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end WikiPhysics.HistoryOfElectromagneticTheory
