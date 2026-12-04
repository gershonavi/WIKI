import WikiPhysics.Basic

/-!
# רשימת מזונים (List of mesons)

Masses in MeV/c², lifetimes in seconds; measured values with error bars are axioms.
-/

namespace WikiPhysics.Mesons

/-! ## Helicity suppression in π⁺ decay

At tree level, Γ(π⁺ → e⁺ν) / Γ(π⁺ → μ⁺ν) = (m_e/m_μ)² · ((m_π² − m_e²)/(m_π² − m_μ²))².
The factor (m_e/m_μ)² comes from the helicity flip the V−A interaction requires; the second
factor is phase space. -/

def me : ℝ := 0.51099895
def mmu : ℝ := 105.6583755
def mpi : ℝ := 139.57039

noncomputable def ratioTree : ℝ := (me / mmu) ^ 2 * ((mpi ^ 2 - me ^ 2) / (mpi ^ 2 - mmu ^ 2)) ^ 2

/-- The tree-level ratio is about 1.283 × 10⁻⁴: the electron mode is suppressed 8000-fold even
though it has far more phase space. -/
theorem helicity_ratio : 1.28e-4 < ratioTree ∧ ratioTree < 1.29e-4 := by
  unfold ratioTree me mmu mpi; constructor <;> norm_num

/-- Phase space alone would favour the electron by a factor of more than 2. -/
theorem phase_space_favours_electron :
    2 < (mpi ^ 2 - me ^ 2) / (mpi ^ 2 - mmu ^ 2) := by
  unfold me mmu mpi; norm_num

/-! ## Decay length: L = γ β c τ -/

/-- c τ for the charged pion: 299792458 × 2.6033 × 10⁻⁸ s ≈ 7.80 m. -/
theorem pion_ctau : 7.80 < 299792458 * (2.6033e-8 : ℝ) ∧ 299792458 * (2.6033e-8 : ℝ) < 7.81 := by
  constructor <;> norm_num

/-- A 10 GeV/c pion has βγ = p/(mc) = 10000/139.57 ≈ 71.65, so it flies about 559 m on average. -/
theorem pion_10GeV_length :
    558 < 10000 / 139.57039 * (299792458 * (2.6033e-8 : ℝ)) ∧
      10000 / 139.57039 * (299792458 * (2.6033e-8 : ℝ)) < 560 := by
  constructor <;> norm_num

/-- K⁰_L lives about 571 times longer than K⁰_S. -/
theorem kaon_lifetime_ratio : 570 < (5.116e-8 : ℝ) / 8.954e-11 ∧ (5.116e-8 : ℝ) / 8.954e-11 < 572 := by
  constructor <;> norm_num

/-! ## ρ(770): lifetime from the width, τ = ħ/Γ

Γ(ρ) = 149.1 ± 0.8 MeV (axiom); ħ = 6.582119569 × 10⁻²² MeV s. -/

def hbar_MeVs : ℝ := 6.582119569e-22
axiom Gamma_rho : ℝ
axiom Gamma_rho_bar : 148.3 ≤ Gamma_rho ∧ Gamma_rho ≤ 149.9

/-- τ = ħ/Γ is between 4.39 and 4.44 × 10⁻²⁴ s, inside the table's 4.41 ± 0.02 (to rounding)
and well within 4.45 ± 0.03 for the ρ⁰. -/
theorem rho_lifetime : 4.39e-24 ≤ hbar_MeVs / Gamma_rho ∧ hbar_MeVs / Gamma_rho ≤ 4.44e-24 := by
  obtain ⟨g1, g2⟩ := Gamma_rho_bar
  have hg : 0 < Gamma_rho := by linarith
  unfold hbar_MeVs
  constructor
  · rw [le_div_iff₀ hg]; nlinarith
  · rw [div_le_iff₀ hg]; nlinarith

/-! ## Gell-Mann–Okubo for the pseudoscalar octet (squared masses)

4 m_K² = m_π² + 3 m_η². With m_K = (493.677 + 497.614)/2, m_π = (2·139.570 + 134.977)/3 and
m_η = 547.862 the left side is larger by about 6.9 %; the residual is attributed to η–η′ mixing. -/

noncomputable def mK : ℝ := (493.677 + 497.614) / 2
noncomputable def mPi : ℝ := (2 * 139.570 + 134.977) / 3
def mEta : ℝ := 547.862

theorem gmo_pseudoscalar :
    0.06 * (mPi ^ 2 + 3 * mEta ^ 2) < 4 * mK ^ 2 - (mPi ^ 2 + 3 * mEta ^ 2) ∧
      4 * mK ^ 2 - (mPi ^ 2 + 3 * mEta ^ 2) < 0.07 * (mPi ^ 2 + 3 * mEta ^ 2) := by
  unfold mK mPi mEta; constructor <;> norm_num

/-! ## K_L–K_S mass difference

Δm_K = 0.5293 × 10¹⁰ ħ s⁻¹ (PDG). In MeV: Δm_K c² = 0.5293 × 10¹⁰ × 6.582119569 × 10⁻²² MeV
≈ 3.484 × 10⁻¹² MeV (correction no. 23). -/
theorem kaon_mass_difference :
    3.48e-12 < (0.5293e10 : ℝ) * hbar_MeVs ∧ (0.5293e10 : ℝ) * hbar_MeVs < 3.49e-12 := by
  unfold hbar_MeVs; constructor <;> norm_num

/-! ## Yukawa: range of a force carried by mass m is ħ/(mc); for R = 1.4 fm, mc² ≈ 141 MeV -/
theorem yukawa_mass : 140 < (197.327 : ℝ) / 1.4 ∧ (197.327 : ℝ) / 1.4 < 141 := by
  constructor <;> norm_num

/-! ## Quark charges of the mesons -/

theorem pi_plus_charge : (2 / 3 : ℚ) + 1 / 3 = 1 := by norm_num   -- u d̄
theorem K_plus_charge : (2 / 3 : ℚ) + 1 / 3 = 1 := by norm_num    -- u s̄
theorem D_zero_charge : (2 / 3 : ℚ) - 2 / 3 = 0 := by norm_num    -- c ū
theorem B_plus_charge : (2 / 3 : ℚ) + 1 / 3 = 1 := by norm_num    -- u b̄

end WikiPhysics.Mesons
