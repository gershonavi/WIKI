import WikiPhysics.Basic

/-!
# Spectral line — worked numbers

* Balmer Hα from the Rydberg formula 1/λ = R_M (1/2² − 1/3²) with the reduced-mass Rydberg constant
  R_M = R∞/(1 + m_e/M): hydrogen 656.47 nm, infinite nuclear mass 656.11 nm, deuterium 656.29 nm;
  the measured Hα (vacuum) singles out hydrogen with the reduced mass;
* Doppler width of Hα at 10 000 K: λ√(8kT ln2/(mc²)) ≈ 0.047 nm;
* sodium D₂: natural width 1/(2πτ) ≈ 9.8 MHz for τ = 16.2 ns, Doppler width ≈ 1.7 GHz at 500 K.
-/

namespace WikiPhysics.SpectralLine

def Rinf : ℝ := 10973731.568157

/-- Hα wavelength in nm for a nucleus with m_e/M = r: 10⁹ / (R∞/(1+r) · 5/36). -/
noncomputable def lamHa (r : ℝ) : ℝ := 1e9 / (Rinf / (1 + r) * (5 / 36))

/-- Hydrogen (m_e/m_p = 1/1836.15267343): λ ∈ (656.46, 656.48) nm. -/
theorem lam_H : (656.46 : ℝ) < lamHa (1 / 1836.15267343) ∧ lamHa (1 / 1836.15267343) < 656.48 := by
  unfold lamHa Rinf; constructor <;> norm_num

/-- Measured Hα (vacuum, fine-structure-weighted): 656.46 ± 0.02 nm. -/
axiom lamHa_exp : ℝ
axiom lamHa_measured : (pm 656.46 0.02).mem lamHa_exp

theorem hydrogen_within_error_bar : (pm 656.46 0.02).mem (lamHa (1 / 1836.15267343)) := by
  obtain ⟨h1, h2⟩ := lam_H
  constructor
  · change (656.46 : ℝ) - 0.02 ≤ _; linarith
  · change _ ≤ (656.46 : ℝ) + 0.02; linarith

/-- An infinitely heavy nucleus (r = 0) gives 656.11 nm: excluded — the line "weighs" the proton. -/
theorem infinite_mass_excluded : ¬ (pm 656.46 0.02).mem (lamHa 0) := by
  unfold lamHa Rinf; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Deuterium (m_e/m_d = 1/3670.48296788) gives 656.29 nm: excluded (Urey's isotope shift). -/
theorem deuterium_excluded : ¬ (pm 656.46 0.02).mem (lamHa (1 / 3670.48296788)) := by
  unfold lamHa Rinf; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Doppler: 8 k T ln2 /(m_H c²) at 10⁴ K with ln 2 ∈ (0.6931, 0.6932): ∈ (5.08, 5.09) × 10⁻⁹. -/
theorem doppler_Ha_sq (l2 : ℝ) (h1 : 0.6931 < l2) (h2 : l2 < 0.6932) :
    (5.08e-9 : ℝ) < 8 * kB * 1e4 * l2 / (1.6735575e-27 * c ^ 2) ∧
    8 * kB * 1e4 * l2 / (1.6735575e-27 * c ^ 2) < (5.09e-9 : ℝ) := by
  unfold kB c
  have hpos : (0 : ℝ) < 1.6735575e-27 * 299792458 ^ 2 := by norm_num
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- … so Δλ = 656.47 nm × √(5.08…5.09 × 10⁻⁹) ∈ (0.0467, 0.0469) nm (using √ bounds 7.127e-5 … 7.135e-5). -/
theorem doppler_Ha_width (s : ℝ) (h1 : 7.127e-5 < s) (h2 : s < 7.135e-5) :
    (0.0467 : ℝ) < 656.47 * s ∧ 656.47 * s < 0.0469 := by
  constructor <;> nlinarith

/-- Natural width of Na D₂: 1/(2π · 16.2 ns) ∈ (9.8, 9.9) MHz. -/
theorem natural_width : (9.8e6 : ℝ) < 1 / (2 * Real.pi * 16.2e-9) ∧ 1 / (2 * Real.pi * 16.2e-9) < 9.9e6 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 2 * Real.pi * 16.2e-9 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Doppler width of Na D₂ at 500 K: ν₀ v/c with ν₀ = 5.0885 × 10¹⁴ Hz and
v = √(8kT ln2/m) ∈ (1001, 1002) m/s: ∈ (1.69, 1.71) GHz, i.e. ≈ 170 natural widths. -/
theorem doppler_Na (v : ℝ) (h1 : 1001 < v) (h2 : v < 1002) :
    (1.69e9 : ℝ) < 5.0885e14 * v / c ∧ 5.0885e14 * v / c < (1.71e9 : ℝ) := by
  unfold c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.SpectralLine
