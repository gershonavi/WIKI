import WikiPhysics.Basic

/-!
# Absorption spectroscopy — hydrogen lines from the Rydberg constant, and the deuterium shift

* Experimental axiom: the Rydberg constant, CODATA 2018: R∞ = 10 973 731.568160 ± 0.000021 m⁻¹
  (itself obtained mainly from hydrogen and deuterium spectroscopy).
* Within: with the reduced-mass factor 1 + mₑ/mₚ (mₚ/mₑ = 1836.15267343), the Bohr-model
  Lyman-α wavelength 1/(¾R_H) lies in [121.5684, 121.5685] nm for every R∞ in the bar. This is a
  propagation of the bar; the measured line (≈ 121.567 nm) differs by fine structure and the Lamb
  shift, which the Bohr formula leaves out.
* Excluded: the same formula without the reduced-mass correction, 121.5023 nm.
* Calculations: the Hα–Dα isotope shift 36/(5R_H) − 36/(5R_D) with m_d/mₑ = 3670.48296788 is
  between 0.1785 and 0.1787 nm (the shift Urey used to discover deuterium in 1932).
-/

namespace WikiPhysics.AbsorptionSpectroscopy

axiom rydberg : ℝ
axiom codata2018_R : (pm 10973731.568160 0.000021).mem rydberg

theorem lyman_alpha_within_error_bar (r : ℝ) (hr : (pm 10973731.568160 0.000021).mem r) :
    121.5684 ≤ 1e9 * (1 + 1 / 1836.15267343) / (0.75 * r) ∧
      1e9 * (1 + 1 / 1836.15267343) / (0.75 * r) ≤ 121.5685 := by
  unfold pm Bar.mem at hr; obtain ⟨h1, h2⟩ := hr
  have hpos : 0 < 0.75 * r := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem no_reduced_mass_excluded (r : ℝ) (hr : (pm 10973731.568160 0.000021).mem r) :
    1e9 / (0.75 * r) < 121.5684 := by
  unfold pm Bar.mem at hr; obtain ⟨h1, _⟩ := hr
  have hpos : 0 < 0.75 * r := by linarith
  rw [div_lt_iff₀ hpos]; nlinarith

theorem deuterium_shift :
    (0.1785 : ℝ) ≤ 36e9 * (1 + 1 / 1836.15267343) / (5 * 10973731.568160)
        - 36e9 * (1 + 1 / 3670.48296788) / (5 * 10973731.568160) ∧
      (36e9 : ℝ) * (1 + 1 / 1836.15267343) / (5 * 10973731.568160)
        - 36e9 * (1 + 1 / 3670.48296788) / (5 * 10973731.568160) ≤ 0.1787 := by
  have hK1 : (656.11 : ℝ) ≤ 36e9 / (5 * 10973731.568160) := by
    rw [le_div_iff₀ (by norm_num)]; norm_num
  have hK2 : 36e9 / (5 * 10973731.568160) ≤ (656.12 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have ha1 : (5.44617e-4 : ℝ) ≤ 1 / 1836.15267343 := by
    rw [le_div_iff₀ (by norm_num)]; norm_num
  have ha2 : 1 / 1836.15267343 ≤ (5.446171e-4 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have hb1 : (2.724437e-4 : ℝ) ≤ 1 / 3670.48296788 := by
    rw [le_div_iff₀ (by norm_num)]; norm_num
  have hb2 : 1 / 3670.48296788 ≤ (2.724438e-4 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have e : (36e9 : ℝ) * (1 + 1 / 1836.15267343) / (5 * 10973731.568160)
        - 36e9 * (1 + 1 / 3670.48296788) / (5 * 10973731.568160)
      = (36e9 : ℝ) / (5 * 10973731.568160) * (1 / 1836.15267343 - 1 / 3670.48296788) := by ring
  rw [e]
  constructor <;> nlinarith

end WikiPhysics.AbsorptionSpectroscopy
