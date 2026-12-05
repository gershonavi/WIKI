import WikiPhysics.Basic

/-!
# Particle decay (דעיכת חלקיקים)

Masses in MeV (PDG): m_π = 139.57039, m_μ = 105.6583755, m_e = 0.51099895.
* Muon storage ring at the magic momentum: γ² = 1 + 1/a_μ, a_μ = 0.00116592 ⇒ γ ∈ (29.30, 29.31);
  dilated lifetime γ·2.1969811 µs lies inside the CERN measurement 64.419 ± 0.058 µs (Bailey et al. 1977);
  "no time dilation" (2.197 µs) is excluded.
* Two-body decay π⁺ → μ⁺ν: p = (m_π² − m_μ²)/(2m_π) ∈ (29.79, 29.80) MeV/c.
* Helicity suppression: R = Γ(π→eν)/Γ(π→μν) = (m_e/m_μ)²·[(m_π² − m_e²)/(m_π² − m_μ²)]² ∈ (1.283, 1.284)·10⁻⁴
  at tree level; with radiative corrections the Standard Model gives 1.2352·10⁻⁴, inside PIENU's
  (1.2344 ± 0.0030)·10⁻⁴. A pion without helicity suppression (ratio ≈ 5.49) is excluded.
* Muon lifetime from the Fermi constant: τ = ħ·192π³/(G_F² m_μ⁵) ∈ (2.18, 2.19) µs.
* Lepton universality: τ_τ ≈ τ_μ (m_μ/m_τ)⁵ · B(τ→eνν̄) ∈ (290, 292) fs, within 1 % of the measured 290.3 fs.
* Z boson: τ = ħ/Γ = 6.582119569·10⁻²⁵ GeV·s / 2.4952 GeV ∈ (2.63, 2.64)·10⁻²⁵ s. The number of light neutrinos
  from the invisible width, 2.9963 ± 0.0074, contains 3 and excludes 2 and 4.
-/

namespace WikiPhysics.ParticleDecay

theorem magic_gamma (g : ℝ) (hg : 0 < g) (h : g ^ 2 = 1 + 1 / 0.00116592) : 29.30 < g ∧ g < 29.31 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ hg.le hn 2
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 2
    rw [h] at this; norm_num at this

axiom tau_lab : ℝ
axiom tau_lab_bar : (pm 64.419 0.058).mem tau_lab

theorem dilation_within_error_bar (g : ℝ) (h1 : 29.30 < g) (h2 : g < 29.31) :
    (pm 64.419 0.058).mem (g * 2.1969811) := by
  constructor
  · show (64.419 : ℝ) - 0.058 ≤ g * 2.1969811; nlinarith
  · show g * 2.1969811 ≤ (64.419 : ℝ) + 0.058; nlinarith

theorem no_dilation_excluded : ¬ (pm 64.419 0.058).mem 2.1969811 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem pion_two_body : (29.79 : ℝ) < (139.57039 ^ 2 - 105.6583755 ^ 2) / (2 * 139.57039) ∧
    (139.57039 ^ 2 - 105.6583755 ^ 2) / (2 * 139.57039) < (29.80 : ℝ) := by norm_num

noncomputable def Rtree : ℝ :=
  (0.51099895 / 105.6583755) ^ 2 * ((139.57039 ^ 2 - 0.51099895 ^ 2) / (139.57039 ^ 2 - 105.6583755 ^ 2)) ^ 2

theorem helicity_tree : 1.283e-4 < Rtree ∧ Rtree < 1.284e-4 := by unfold Rtree; constructor <;> norm_num

axiom R_pienu : ℝ
axiom R_pienu_bar : (pm 1.2344e-4 0.0030e-4).mem R_pienu

theorem sm_within_error_bar : (pm 1.2344e-4 0.0030e-4).mem 1.2352e-4 := by constructor <;> norm_num

theorem tree_within_five_percent : |Rtree - 1.2344e-4| < 0.05 * 1.2344e-4 := by
  unfold Rtree; rw [abs_lt]; constructor <;> norm_num

theorem no_helicity_suppression_excluded :
    ¬ (pm 1.2344e-4 0.0030e-4).mem (((139.57039 ^ 2 - 0.51099895 ^ 2) / (139.57039 ^ 2 - 105.6583755 ^ 2)) ^ 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem muon_lifetime_fermi : 2.18e-6 < 6.582119569e-25 * (192 * Real.pi ^ 3) / ((1.1663787e-5) ^ 2 * 0.1056583755 ^ 5) ∧
    6.582119569e-25 * (192 * Real.pi ^ 3) / ((1.1663787e-5) ^ 2 * 0.1056583755 ^ 5) < 2.19e-6 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have h3a : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have h3b : Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 := pow_lt_pow_left₀ p2 (by positivity) (by norm_num)
  have hp : (0 : ℝ) < (1.1663787e-5) ^ 2 * 0.1056583755 ^ 5 := by norm_num
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem tau_lepton_universality :
    (290e-15 : ℝ) < 2.1969811e-6 * (105.6583755 / 1776.86) ^ 5 * 0.1782 ∧
    2.1969811e-6 * (105.6583755 / 1776.86) ^ 5 * 0.1782 < (292e-15 : ℝ) := by norm_num

theorem z_lifetime : (2.63e-25 : ℝ) < 6.582119569e-25 / 2.4952 ∧ 6.582119569e-25 / 2.4952 < (2.64e-25 : ℝ) := by
  norm_num

axiom N_nu : ℝ
axiom N_nu_bar : (pm 2.9963 0.0074).mem N_nu

theorem three_neutrinos_within_error_bar : (pm 2.9963 0.0074).mem 3 := by constructor <;> norm_num
theorem two_neutrinos_excluded : ¬ (pm 2.9963 0.0074).mem 2 := by rintro ⟨h1, h2⟩; revert h1 h2; norm_num
theorem four_neutrinos_excluded : ¬ (pm 2.9963 0.0074).mem 4 := by rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.ParticleDecay
