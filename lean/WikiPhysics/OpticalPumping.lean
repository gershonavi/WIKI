import WikiPhysics.Basic

/-!
# Optical pumping (שאיבה אופטית)

* Two-level rate equations: with pump rate W and lifetime τ, (N₂ − N₁)/N = −1/(2Wτ + 1) < 0 — never inverted.
  Three-level: (Wτ − 1)/(Wτ + 1) > 0 only for Wτ > 1. Four-level: Wτ/(Wτ + 1) > 0 for any W > 0.
* Ruby threshold: half of 1.6·10¹⁹ Cr ions/cm³ at hν = 1.786 eV store ≈ 2.29 J/cm³.
* Nd:YAG quantum defect: 808/1064 ≈ 0.759 of the pump photon energy becomes laser light.
* Kastler pumping on D1 (J = ½ → J' = ½): from m' = +½ the decay branches are 1/3 (to the dark m = +½) and
  2/3 (back to m = −½); after 10 absorptions less than 2 % is left; on average 3 photons per atom.
  Steady polarisation P = (R/3)/(R/3 + γ): R = 10⁴ s⁻¹, γ = 100 s⁻¹ gives 97 – 98 %.
* Weak-field g_F (g_J = 2, nucleus neglected): ⁸⁷Rb (I = 3/2, F = 2): 1/2; ⁸⁵Rb (I = 5/2, F = 3): 1/3;
  resonance ratio 3/2; ⁸⁷Rb: 1.3996 MHz/G × ½ ≈ 0.700 MHz/G.
* Rb ground state g_J = 2.00233113(20) (measured): within 10⁻⁵ of the free-electron g = 2.00231930436;
  Dirac's g = 2 excluded; the free-electron value is also excluded at the measurement precision
  (binding corrections are visible).
-/

namespace WikiPhysics.OpticalPumping

theorem two_level_never_inverted (W : ℝ) (hW : 0 ≤ W) : -1 / (2 * W + 1) < 0 := by
  apply div_neg_of_neg_of_pos (by norm_num); linarith

theorem three_level_threshold (W : ℝ) (hW : 0 ≤ W) : 0 < (W - 1) / (W + 1) ↔ 1 < W := by
  have h : 0 < W + 1 := by linarith
  rw [div_pos_iff_of_pos_right h]; constructor <;> intro h' <;> linarith

theorem four_level_always (W : ℝ) (hW : 0 < W) : 0 < W / (W + 1) := by positivity

theorem ruby_threshold_energy :
    (2.2 : ℝ) < 0.8e19 * (1239.84 / 694.3 * 1.602176634e-19) ∧
    0.8e19 * (1239.84 / 694.3 * 1.602176634e-19) < (2.4 : ℝ) := by norm_num

theorem nd_yag_quantum_defect : (0.75 : ℝ) < 808 / 1064 ∧ (808 : ℝ) / 1064 < 0.76 := by norm_num

theorem d1_branching : (1 : ℝ) / 3 + 2 / 3 = 1 := by norm_num

theorem ten_absorptions : ((2 : ℝ) / 3) ^ 10 < 0.02 := by norm_num

theorem mean_photons : (1 : ℝ) / (1 / 3) = 3 := by norm_num

theorem steady_polarisation :
    (0.97 : ℝ) < (1e4 / 3) / (1e4 / 3 + 100) ∧ (1e4 / 3) / (1e4 / 3 + 100) < (0.98 : ℝ) := by norm_num

/-- Landé factor of a hyperfine level, electron part only (g_J = 2). -/
def gF (F I J : ℚ) : ℚ := 2 * (F * (F + 1) - I * (I + 1) + J * (J + 1)) / (2 * F * (F + 1))

theorem gF_Rb87 : gF 2 (3 / 2) (1 / 2) = 1 / 2 := by unfold gF; norm_num
theorem gF_Rb85 : gF 3 (5 / 2) (1 / 2) = 1 / 3 := by unfold gF; norm_num
theorem resonance_ratio : gF 2 (3 / 2) (1 / 2) / gF 3 (5 / 2) (1 / 2) = 3 / 2 := by unfold gF; norm_num

theorem larmor_Rb87 : (1.3996 : ℝ) * (1 / 2) = 0.6998 := by norm_num

axiom gJ_Rb : ℝ
axiom gJ_Rb_bar : (pm 2.00233113 2e-8).mem gJ_Rb

theorem free_electron_within_1e5 (g : ℝ) (hg : (pm 2.00233113 2e-8).mem g) :
    |2.00231930436 - g| < 1e-5 * g := by
  obtain ⟨h1, h2⟩ := hg
  norm_num at h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem dirac_excluded (g : ℝ) (hg : (pm 2.00233113 2e-8).mem g) : ¬ (|2 - g| < 1e-5 * g) := by
  obtain ⟨h1, h2⟩ := hg
  norm_num at h1 h2
  rw [abs_lt]; rintro ⟨h, _⟩; linarith

theorem free_electron_excluded_at_precision : ¬ (pm 2.00233113 2e-8).mem 2.00231930436 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.OpticalPumping
