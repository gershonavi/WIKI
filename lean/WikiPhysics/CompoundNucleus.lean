import WikiPhysics.Basic

/-!
# Compound nucleus (גרעין מורכב)

* **Experimental axioms (our bars).** Resonance parameters of the 6.674 eV s-wave
  resonance of U-238 (evaluated data): neutron width Γₙ = 1.493 meV and radiative width
  Γ_γ = 23.0 meV. The bars ±0.010 meV and ±0.3 meV are **ours** (rounded, of the order of
  the spread between evaluations), not quoted published uncertainties.
* **Propagation only.** From the bars: the radiative branching ratio Γ_γ/Γ lies between
  0.93 and 0.95, and the lifetime ħ/Γ between 2.6 × 10⁻¹⁴ and 2.8 × 10⁻¹⁴ s. No
  independent lifetime measurement is compared.
* **Breit–Wigner algebra.** The Lorentzian `(Γ/2)²/((E−E_r)² + (Γ/2)²)` equals 1/2 at
  `E = E_r ± Γ/2` and 1/101 at `E = E_r ± 5Γ`; the peak cross section with central
  values, `4π ƛ² Γₙ/Γ` with ƛ² = 31047.7 b, lies between 2.37 × 10⁴ and 2.39 × 10⁴ b.
* **Excitation energy.** 3.94 + 14·208/209 ≈ 17.87 MeV.
-/

namespace WikiPhysics.CompoundNucleus

axiom Gn : ℝ
axiom Gn_bar : (pm 1.493e-3 0.010e-3).mem Gn
axiom Gg : ℝ
axiom Gg_bar : (pm 23.0e-3 0.3e-3).mem Gg

theorem branching_bounds : 0.93 < Gg / (Gn + Gg) ∧ Gg / (Gn + Gg) < 0.95 := by
  obtain ⟨a1, a2⟩ := Gn_bar
  obtain ⟨b1, b2⟩ := Gg_bar
  simp only [pm] at a1 a2 b1 b2
  have hpos : 0 < Gn + Gg := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- ħ in eV s. -/
def hbar_eVs : ℝ := 6.582119569e-16

theorem lifetime_bounds : 2.6e-14 < hbar_eVs / (Gn + Gg) ∧ hbar_eVs / (Gn + Gg) < 2.8e-14 := by
  obtain ⟨a1, a2⟩ := Gn_bar
  obtain ⟨b1, b2⟩ := Gg_bar
  simp only [pm] at a1 a2 b1 b2
  have hpos : 0 < Gn + Gg := by linarith
  unfold hbar_eVs
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem half_maximum (G : ℝ) (hG : G ≠ 0) :
    (G / 2) ^ 2 / ((G / 2) ^ 2 + (G / 2) ^ 2) = 1 / 2 := by
  have h : (G / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hG two_ne_zero)
  first
  | (field_simp; ring)
  | field_simp

theorem five_widths (G : ℝ) (hG : G ≠ 0) :
    (G / 2) ^ 2 / ((5 * G) ^ 2 + (G / 2) ^ 2) = 1 / 101 := by
  have h : G ^ 2 ≠ 0 := pow_ne_zero 2 hG
  first
  | (field_simp; ring)
  | field_simp

theorem peak_cross_section :
    (2.37e4:ℝ) < 4 * Real.pi * 31047.7 * 1.493 / 24.493 ∧
    4 * Real.pi * 31047.7 * 1.493 / 24.493 < (2.39e4:ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem excitation_Pb209 : (17.86:ℝ) < 3.94 + 14 * 208 / 209 ∧ (3.94:ℝ) + 14 * 208 / 209 < 17.88 := by
  constructor <;> norm_num

end WikiPhysics.CompoundNucleus
