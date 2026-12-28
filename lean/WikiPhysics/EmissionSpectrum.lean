import WikiPhysics.Basic

/-!
# Emission spectrum — ספקטרום פליטה

* `rydberg_from_constants`: R∞ = m_e e⁴/(8 ε₀² h³ c) lies between 1.0973e7 and 1.0974e7 m⁻¹, from the exact SI constants, the CODATA axiom
  for m_e and ε₀ entered as 8.8541878e-12.
* `balmer_*`: vacuum wavelengths of the four visible lines with R_H = 1.0967758e7.
* `half_width`: at v² = 2 ln2 kT/m the Maxwell factor is 1/2; `doppler_width`: (Δλ/λ)² for hydrogen at 10⁴ K.
* `sodium_doublet`, `quasar_redshift`: worked numbers.

**Experimental axiom**: the vacuum wavelength of the red hydrogen line, 656.47 ± 0.02 nm (handbook value; the bar is OURS and covers the
fine structure). `h_alpha_within_error_bar`: Balmer's formula falls in the bar.
`infinite_mass_outside`: with R∞ instead of R_H the prediction, 656.11 nm, does not.

**Not checked:** intensities, natural widths, table entries for other elements.

Also: `bohr_radius`, `bohr_energy` (algebra of the Bohr model), `ritz_sum`, `rotational_lines`, `lorentz_half` (half maximum of a natural line).
The Einstein coefficient, the CO bond length and the line-ratio thermometer were computed by script, not here.
-/

namespace WikiPhysics.EmissionSpectrum

noncomputable section

def eps0 : ℝ := 8.8541878e-12
def RH : ℝ := 1.0967758e7

theorem rydberg_from_constants : 1.0973e7 < m_e * e ^ 4 / (8 * eps0 ^ 2 * h ^ 3 * c) ∧
    m_e * e ^ 4 / (8 * eps0 ^ 2 * h ^ 3 * c) < 1.0974e7 := by
  obtain ⟨a, b⟩ := m_e_bar
  have e1 : m_e * e ^ 4 / (8 * eps0 ^ 2 * h ^ 3 * c) = m_e * (e ^ 4 / (8 * eps0 ^ 2 * h ^ 3 * c)) := by ring
  have k1 : (1.20466e37 : ℝ) < e ^ 4 / (8 * eps0 ^ 2 * h ^ 3 * c) := by unfold e eps0 h c; norm_num
  have k2 : e ^ 4 / (8 * eps0 ^ 2 * h ^ 3 * c) < (1.20467e37 : ℝ) := by unfold e eps0 h c; norm_num
  have hm := m_e_pos
  rw [e1]
  constructor
  · calc (1.0973e7 : ℝ) < 9.1093837111e-31 * 1.20466e37 := by norm_num
      _ ≤ m_e * 1.20466e37 := mul_le_mul_of_nonneg_right a (by norm_num)
      _ < _ := mul_lt_mul_of_pos_left k1 hm
  · calc m_e * (e ^ 4 / (8 * eps0 ^ 2 * h ^ 3 * c)) < m_e * 1.20467e37 := mul_lt_mul_of_pos_left k2 hm
      _ ≤ 9.1093837167e-31 * 1.20467e37 := mul_le_mul_of_nonneg_right b (by norm_num)
      _ < 1.0974e7 := by norm_num

/-- wavelength in nm of the jump n → 2 -/
def balmer (R n : ℝ) : ℝ := 1e9 / (R * (1 / 4 - 1 / n ^ 2))

theorem balmer_lines : |balmer RH 4 - 486.27| < 0.01 ∧ |balmer RH 5 - 434.17| < 0.01 ∧ |balmer RH 6 - 410.29| < 0.01 := by
  unfold balmer RH; refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

axiom lambda_Ha : ℝ
/-- nm in vacuum; handbook value, our bar -/
axiom lambda_Ha_bar : (pm 656.47 0.02).mem lambda_Ha

theorem h_alpha_within_error_bar : (pm 656.47 0.02).mem (balmer RH 3) := by
  unfold balmer RH; constructor <;> norm_num [pm]

theorem infinite_mass_outside : balmer 1.09737316e7 3 < lambda_Ha := by
  obtain ⟨a, _⟩ := lambda_Ha_bar
  have h1 : balmer 1.09737316e7 3 < 656.2 := by unfold balmer; norm_num
  have h2 : (656.2 : ℝ) < 656.47 - 0.02 := by norm_num
  exact lt_trans h1 (lt_of_lt_of_le h2 a)

theorem half_width (m kT v : ℝ) (hm : m ≠ 0) (hk : kT ≠ 0) (hv : v ^ 2 = 2 * Real.log 2 * kT / m) :
    Real.exp (-(m * v ^ 2 / (2 * kT))) = 1 / 2 := by
  have e1 : m * v ^ 2 / (2 * kT) = Real.log 2 := by
    rw [hv]; first | (field_simp; done) | (field_simp; ring)
  rw [e1, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem doppler_width : |656.47 ^ 2 * (8 * 0.693147 * kB * 1e4 / (1.6735e-27 * c ^ 2)) - 0.0468 ^ 2| < 1e-5 := by
  unfold kB c; rw [abs_lt]; constructor <;> norm_num

theorem sodium_doublet : |1239.842 / 588.995 - 1239.842 / 589.592 - (0.00213 : ℝ)| < 0.00001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem quasar_redshift : |656.5 * 1.158 - (760.2 : ℝ)| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

/-- Bohr model: m v² r = k and m v r = n ħ give m k r = (n ħ)² -/
theorem bohr_radius (m k r v n hb : ℝ) (h1 : m * v ^ 2 * r = k) (h2 : m * v * r = n * hb) : m * k * r = (n * hb) ^ 2 := by
  rw [← h2, ← h1]; ring

theorem bohr_energy (m k r v : ℝ) (h1 : m * v ^ 2 = k / r) : m * v ^ 2 / 2 - k / r = -(k / r) / 2 := by
  rw [h1]; ring

theorem ritz_sum (R : ℝ) : R * (1 - 1 / 9) = R * (1 / 4 - 1 / 9) + R * (1 - 1 / 4) := by ring

theorem rotational_lines (B J : ℝ) : B * ((J + 1) * (J + 2) - J * (J + 1)) = 2 * B * (J + 1) := by ring

theorem lorentz_half (t : ℝ) (ht : t ≠ 0) : 1 / ((1 / (2 * t)) ^ 2 + 1 / (4 * t ^ 2)) = 1 / (1 / (4 * t ^ 2)) / 2 := by
  have e : (1 / (2 * t)) ^ 2 = 1 / (4 * t ^ 2) := by first | ring1 | (field_simp; done) | (field_simp; ring1)
  have h : (1 / (4 * t ^ 2) : ℝ) ≠ 0 := by positivity
  rw [e]
  generalize 1 / (4 * t ^ 2) = x at h
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

end

end WikiPhysics.EmissionSpectrum
