import WikiPhysics.Basic

/-!
# Wavelength — אורך גל

* `space_period`, `crest_speed`: cos(2π(x/λ − t/T)) repeats after λ, and a crest advances by λ/T · Δt.
* `snell_from_wavelength`: equal crest spacing along the boundary gives n₁ sin θ₁ = n₂ sin θ₂ (stated for the sines).
* `deep_water`: ω² = g k with ω = 2π/T, k = 2π/λ gives λ = g T²/(2π).
* `standing_wave`: cos(a − b) − cos(a + b) = 2 sin a sin b.
* `aliasing`: at the lattice points j a the waves k and k + 2π/a coincide (for cosines).
* numerical examples: radio, note A, microwave oven, He–Ne laser in water, double slit, grating, krypton metre, photon energy.
* `slow_electron`: the constant 1.226 nm·√V, using m_e with its CODATA bar.

**Experimental axioms:** the frequency and the vacuum wavelength of the methane-stabilized laser (Evenson et al. 1972), with the published one-sigma bars:
f = 88.376181627(50) THz, λ = 3.392231376(12) μm. The frequency was checked against the NIST report; the wavelength is quoted from memory of the paper.
`c_within_two_sigma`: the speed of light of the SI lies within two standard uncertainties of f λ, for the central values, and
`c_outside_one_sigma`: it does not lie within one. The metre was then tied to a krypton line whose asymmetry limited the comparison.

**Not checked:** the diffraction factor 1.22 and the wavelength ranges of the table.
-/

namespace WikiPhysics.WavelengthBasics

noncomputable section

open Real

theorem space_period (x t l T : ℝ) (hl : l ≠ 0) : Real.cos (2 * π * ((x + l) / l - t / T)) = Real.cos (2 * π * (x / l - t / T)) := by
  have e : 2 * π * ((x + l) / l - t / T) = 2 * π * (x / l - t / T) + 2 * π := by
    rw [add_div, div_self hl]; ring
  rw [e, Real.cos_add_two_pi]

theorem crest_speed (x1 x2 t1 t2 l T : ℝ) (hl : l ≠ 0) (h : x1 / l - t1 / T = x2 / l - t2 / T) :
    x2 - x1 = l / T * (t2 - t1) := by
  have h2 : (x2 - x1) / l = (t2 - t1) / T := by
    rw [sub_div, sub_div]; linarith
  have h3 : x2 - x1 = l * ((x2 - x1) / l) := by
    first | (field_simp; done) | (field_simp; ring1)
  rw [h3, h2]; ring

theorem snell_from_wavelength (l0 n1 n2 s1 s2 : ℝ) (hl : l0 ≠ 0) (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0) (h1 : s1 ≠ 0) (h2 : s2 ≠ 0)
    (h : (l0 / n1) / s1 = (l0 / n2) / s2) : n1 * s1 = n2 * s2 := by
  rw [div_div, div_div, div_eq_div_iff (mul_ne_zero hn1 h1) (mul_ne_zero hn2 h2)] at h
  exact (mul_left_cancel₀ hl h).symm

theorem deep_water (g T l : ℝ) (hT : T ≠ 0) (hl : l ≠ 0) (h : (2 * π / T) ^ 2 = g * (2 * π / l)) : l = g * T ^ 2 / (2 * π) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have h2 : (2 * π) ^ 2 * l = g * (2 * π) * T ^ 2 := by
    rw [div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 hT) hl] at h
    linarith
  rw [eq_div_iff (by positivity)]
  have h3 : (2 * π) * (l * (2 * π)) = (2 * π) * (g * T ^ 2) := by linarith
  exact mul_left_cancel₀ (by positivity) h3

theorem standing_wave (a b : ℝ) : Real.cos (a - b) - Real.cos (a + b) = 2 * Real.sin a * Real.sin b := by
  rw [Real.cos_sub, Real.cos_add]; ring

theorem aliasing (k a : ℝ) (j : ℤ) (ha : a ≠ 0) : Real.cos ((k + 2 * π / a) * (j * a)) = Real.cos (k * (j * a)) := by
  have e : (k + 2 * π / a) * (j * a) = k * (j * a) + j * (2 * π) := by
    first | (field_simp; done) | (field_simp; ring1)
  rw [e, Real.cos_add_int_mul_two_pi]

theorem examples_sound_radio : |c / 1e8 - 3| < (0.01 : ℝ) ∧ |(343 : ℝ) / 440 - 0.78| < 0.001 ∧ |c / 2.45e9 - 0.1224| < (0.0001 : ℝ) ∧
    (343 : ℝ) / 20 = 17.15 := by
  unfold c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

theorem laser_in_water : |(632.8 : ℝ) / 1.333 - 474.7| < 0.05 := by
  rw [abs_lt]; constructor <;> norm_num

theorem ocean : |(9.80665 : ℝ) * 100 / (2 * π) - 156| < 0.2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h0 : 0 < 2 * π := by positivity
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h0]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h0]; linarith

theorem double_slit : (5.06e-3 : ℝ) * 0.25e-3 / 2 = 6.325e-7 := by norm_num

theorem grating : |(656.3e-9 : ℝ) * 6e5 - 0.3938| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem krypton : |1 / (1650763.73 : ℝ) - 605.780e-9| < 0.001e-9 := by
  rw [abs_lt]; constructor <;> norm_num

theorem photon_energy : |WikiPhysics.h * c / e * 1e9 - 1239.84| < (0.01 : ℝ) := by
  unfold WikiPhysics.h c e
  rw [abs_lt]; constructor <;> norm_num

/-- (h/√(2 m e V))² at V = 1 volt lies between (1.226 nm)² and (1.227 nm)² -/
theorem slow_electron : (1.226e-9 : ℝ) ^ 2 < WikiPhysics.h ^ 2 / (2 * m_e * e) ∧ WikiPhysics.h ^ 2 / (2 * m_e * e) < (1.227e-9 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := m_e_bar
  have hm := m_e_pos
  unfold WikiPhysics.h e
  have h0 : (0 : ℝ) < 2 * m_e * 1.602176634e-19 := by positivity
  constructor
  · rw [lt_div_iff₀ h0]
    calc (1.226e-9 : ℝ) ^ 2 * (2 * m_e * 1.602176634e-19) = ((1.226e-9 : ℝ) ^ 2 * (2 * 1.602176634e-19)) * m_e := by ring
      _ ≤ ((1.226e-9 : ℝ) ^ 2 * (2 * 1.602176634e-19)) * 9.1093837167e-31 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ < (6.62607015e-34 : ℝ) ^ 2 := by norm_num
  · rw [div_lt_iff₀ h0]
    calc (6.62607015e-34 : ℝ) ^ 2 < ((1.227e-9 : ℝ) ^ 2 * (2 * 1.602176634e-19)) * 9.1093837111e-31 := by norm_num
      _ ≤ ((1.227e-9 : ℝ) ^ 2 * (2 * 1.602176634e-19)) * m_e := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (1.227e-9 : ℝ) ^ 2 * (2 * m_e * 1.602176634e-19) := by ring

/-- frequency of the methane-stabilized laser in THz -/
axiom fCH4 : ℝ
axiom fCH4_bar : (pm 88.376181627 0.000000050).mem fCH4
/-- its vacuum wavelength in micrometres -/
axiom lCH4 : ℝ
axiom lCH4_bar : (pm 3.392231376 0.000000012).mem lCH4

/-- f λ in units of 10⁶ m/s: 299.792456.2 ± 1.1 m/s -/
theorem speed_1972 : (299.7924549 : ℝ) < fCH4 * lCH4 ∧ fCH4 * lCH4 < 299.7924575 := by
  obtain ⟨a1, a2⟩ := fCH4_bar
  obtain ⟨b1, b2⟩ := lCH4_bar
  dsimp only [pm] at a1 a2 b1 b2
  have fa : (88.376181577 : ℝ) ≤ fCH4 := by linarith
  have fb : fCH4 ≤ (88.376181677 : ℝ) := by linarith
  have la : (3.392231364 : ℝ) ≤ lCH4 := by linarith
  have lb : lCH4 ≤ (3.392231388 : ℝ) := by linarith
  constructor
  · calc (299.7924549 : ℝ) < 88.376181577 * 3.392231364 := by norm_num
      _ ≤ fCH4 * lCH4 := mul_le_mul fa la (by norm_num) (by linarith)
  · calc fCH4 * lCH4 ≤ 88.376181677 * 3.392231388 := mul_le_mul fb lb (by linarith) (by norm_num)
      _ < 299.7924575 := by norm_num

theorem c_outside_one_sigma : fCH4 * lCH4 < c / 1e6 := by
  have h1 := speed_1972.2
  have h2 : (299.7924575 : ℝ) < c / 1e6 := by unfold c; norm_num
  linarith

theorem c_within_two_sigma : |c - 299792456.2| < (2 * 1.1 : ℝ) := by
  unfold c; rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.WavelengthBasics
