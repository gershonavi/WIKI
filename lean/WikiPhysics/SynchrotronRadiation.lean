import WikiPhysics.Basic

/-!
# Synchrotron radiation — worked numbers

* Sands' constant C_γ = 4π r_e/(3 (m_e c²)³) = 8.846 × 10⁻⁵ m/GeV³ (r_e = 2.8179403262 fm, m_e c² = 0.51099895 MeV);
* the relativistic Larmor power with a = β²c²/ρ: q²a²γ⁴/(6πε₀c³) = q²cβ⁴γ⁴/(6πε₀ρ²);
* LEP (ρ = 3026 m): U₀ = C_γ E⁴/ρ = 2.92 GeV at 100 GeV, 378.9 MeV at 60 GeV;
  measured (Burkhardt, Müller, Wenninger 1999) 382 ± 4 MeV: inside; a wrong E² scaling from the
  45.6 GeV point (219.6 MeV) is excluded;
* electrons vs protons at the same energy and radius: (m_p/m_e)⁴ ≈ 1.137 × 10¹³; LHC 7 TeV: 6.66 keV per turn;
* ESRF dipole (6.04 GeV, ρ = 23.37 m): critical energy (3/2)ħcγ³/ρ ≈ 20.9 keV, opening angle 1/γ ≈ 84.6 μrad;
* apparent transverse speed β sinθ/(1 − β cosθ) at cosθ = β equals γβ;
* Crab Nebula: 1 keV photons in a 3 nT field need γ ≈ 1.39 × 10⁷ (7.1 TeV), which cool in ≈ 20 years.
-/

namespace WikiPhysics.SynchrotronRadiation

theorem C_gamma (p : ℝ) (h1 : 3.14159 < p) (h2 : p < 3.14160) :
    (8.846e-5 : ℝ) < 4 * p * 2.8179403262e-15 / (3 * 0.51099895e-3 ^ 3) ∧
    4 * p * 2.8179403262e-15 / (3 * 0.51099895e-3 ^ 3) < (8.847e-5 : ℝ) := by
  have hd : (0:ℝ) < 3 * 0.51099895e-3 ^ 3 := by norm_num
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem larmor_circular (q ε c ρ β γ : ℝ) (hρ : ρ ≠ 0) (hε : ε ≠ 0) (hc : c ≠ 0) :
    q ^ 2 * (β ^ 2 * c ^ 2 / ρ) ^ 2 * γ ^ 4 / (6 * Real.pi * ε * c ^ 3)
      = q ^ 2 * c * β ^ 4 * γ ^ 4 / (6 * Real.pi * ε * ρ ^ 2) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

theorem lep_100 : (2.92 : ℝ) < 8.8463e-5 * 100 ^ 4 / 3026 ∧ (8.8463e-5 : ℝ) * 100 ^ 4 / 3026 < 2.93 := by
  constructor <;> norm_num

/-- 60 GeV, in MeV. -/
theorem lep_60 : (378.8 : ℝ) < 8.8463e-5 * 60 ^ 4 / 3026 * 1000 ∧ (8.8463e-5 : ℝ) * 60 ^ 4 / 3026 * 1000 < 379.0 := by
  constructor <;> norm_num

axiom U0_exp : ℝ
axiom U0_measured : (pm 382 4).mem U0_exp

theorem E4_within_error_bar : (pm 382 4).mem (8.8463e-5 * 60 ^ 4 / 3026 * 1000) := by
  constructor <;> norm_num

theorem E2_excluded : ¬ (pm 382 4).mem (127 * (60 / 45.625) ^ 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem electron_proton : (1.136e13 : ℝ) < (938.27208816 / 0.51099895) ^ 4 ∧
    (938.27208816 / 0.51099895 : ℝ) ^ 4 < 1.137e13 := by
  constructor <;> norm_num

theorem lhc_loss_keV : (6.66 : ℝ) < 8.8463e-5 * (0.51099895 / 938.27208816) ^ 4 * 7000 ^ 4 / 2803.95 * 1e6 ∧
    (8.8463e-5 : ℝ) * (0.51099895 / 938.27208816) ^ 4 * 7000 ^ 4 / 2803.95 * 1e6 < 6.67 := by
  constructor <;> norm_num

theorem esrf_critical : (20.9 : ℝ) < 1.5 * 1.97326980e-7 * (6.04 / 0.51099895e-3) ^ 3 / 23.37 / 1000 ∧
    (1.5 : ℝ) * 1.97326980e-7 * (6.04 / 0.51099895e-3) ^ 3 / 23.37 / 1000 < 21.0 := by
  constructor <;> norm_num

theorem esrf_angle : (84.6 : ℝ) < 1e6 / (6.04 / 0.51099895e-3) ∧ (1e6 : ℝ) / (6.04 / 0.51099895e-3) < 84.7 := by
  constructor <;> norm_num

/-- At cos θ = β (sin θ = s, s² = 1 − β²): β s/(1 − β·β) = β/s = γβ. -/
theorem superluminal_max (β s : ℝ) (hs : 0 < s) (h : s ^ 2 = 1 - β ^ 2) :
    β * s / (1 - β * β) = β / s := by
  have h1 : 1 - β * β = s ^ 2 := by rw [h]; ring
  rw [h1]; field_simp; ring

/-- Crab: γ² = ν/(1.5 ν_g) with ν = 2.418 × 10¹⁷ Hz, ν_g = 839.8 Hz: γ ∈ (1.38, 1.39) × 10⁷. -/
theorem crab_gamma : (1.38e7 : ℝ) ^ 2 < 2.418e17 / (1.5 * 839.8) ∧ (2.418e17 : ℝ) / (1.5 * 839.8) < 1.39e7 ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.SynchrotronRadiation
