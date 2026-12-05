import WikiPhysics.Basic

/-!
# Four-momentum

Checks for the Hebrew article "ארבע-תנע" (units with `c = 1` where noted):

* the Minkowski norm `E² - (pc)²` is unchanged by a boost `E' = γ(E - βpc)`,
  `p'c = γ(pc - βE)` whenever `γ²(1 - β²) = 1`;
* the four-velocity has norm `c²`: `γ²(c² - v²) = c²`; hence `E² = (pc)² + (mc²)²`;
* the article's example: two particles `(5, ±4)` GeV each have mass 3, together mass 10;
* fixed-target threshold: producing total mass `M` from beam `m_b` on target `m_t` needs
  `E = (M² - m_b² - m_t²)/(2 m_t)`; for `p + p → p + p + p + p̄`, `E = 7 m_p`;
* two-body decay at rest: `p = (M² - m²)/(2M)` for a massless partner; with the measured pion
  and muon masses (axioms with error bars) the muon momentum in `π → μ ν` is
  between 29.78 and 29.80 MeV/c;
* Compton wavelength `h/(m_e c)` between 2.42630 and 2.42632 pm, from the CODATA electron mass.
-/

namespace WikiPhysics.FourMomentum

open WikiPhysics

/-- Lorentz invariance of the Minkowski norm under a boost. -/
theorem boost_invariant (E pc β γ : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ * (E - β * pc)) ^ 2 - (γ * (pc - β * E)) ^ 2 = E ^ 2 - pc ^ 2 := by
  linear_combination (E ^ 2 - pc ^ 2) * hγ

/-- Normalization of the four-velocity. -/
theorem four_velocity_norm (γ v c : ℝ) (hc : c ≠ 0) (hγ : γ ^ 2 * (1 - v ^ 2 / c ^ 2) = 1) :
    (γ * c) ^ 2 - (γ * v) ^ 2 = c ^ 2 := by
  have : γ ^ 2 * (c ^ 2 - v ^ 2) = c ^ 2 := by
    have h2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    field_simp at hγ
    linarith
  linarith [this]

/-- Energy–momentum relation from `E = γmc²`, `p = γmv`. -/
theorem energy_momentum (γ m v c : ℝ) (h : (γ * c) ^ 2 - (γ * v) ^ 2 = c ^ 2) :
    (γ * m * c ^ 2) ^ 2 = (γ * m * v * c) ^ 2 + (m * c ^ 2) ^ 2 := by
  linear_combination (m ^ 2 * c ^ 2) * h

/-- The two-particle example (GeV, `c = 1`). -/
theorem example_masses :
    (5 : ℝ) ^ 2 - 4 ^ 2 = 3 ^ 2 ∧ (5 + 5 : ℝ) ^ 2 - (4 + -4) ^ 2 = 10 ^ 2 := by
  norm_num

/-- Fixed-target threshold: at threshold the products are at rest in the centre-of-mass frame, so
`s = (E + m_t)² - p² = m_b² + m_t² + 2 E m_t` must equal `M²`. -/
theorem threshold (E p mb mt M : ℝ) (hb : E ^ 2 - p ^ 2 = mb ^ 2) (hs : (E + mt) ^ 2 - p ^ 2 = M ^ 2)
    (hmt : mt ≠ 0) : E = (M ^ 2 - mb ^ 2 - mt ^ 2) / (2 * mt) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hmt)]
  linear_combination hs - hb

/-- Antiproton production on a proton at rest: `E = ((4m)² - 2m²)/(2m) = 7m`. -/
theorem antiproton (m : ℝ) (hm : m ≠ 0) : ((4 * m) ^ 2 - m ^ 2 - m ^ 2) / (2 * m) = 7 * m := by
  field_simp <;> ring

/-- Two-body decay of `M` at rest into `m` and a massless particle: energy conservation
`√(p² + m²) + p = M` gives `p = (M² - m²)/(2M)`. -/
theorem two_body (M m p Em : ℝ) (hM : M ≠ 0) (hE : Em ^ 2 = p ^ 2 + m ^ 2) (hc : Em + p = M) :
    p = (M ^ 2 - m ^ 2) / (2 * M) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hM)]
  have hEm : Em = M - p := by linarith
  rw [hEm] at hE
  linear_combination -hE

/-! ## Measured masses (PDG), MeV/c² -/

/-- Charged pion mass. -/
axiom m_pi : ℝ
axiom m_pi_bar : (pm 139.57039 0.00018).mem m_pi

/-- Muon mass. -/
axiom m_mu : ℝ
axiom m_mu_bar : (pm 105.6583755 0.0000023).mem m_mu

/-- The muon momentum in `π⁺ → μ⁺ ν` at rest, `(m_π² - m_μ²)/(2 m_π)`, is 29.79 MeV/c
(measured 29.792). -/
theorem muon_momentum :
    29.78 < (m_pi ^ 2 - m_mu ^ 2) / (2 * m_pi) ∧ (m_pi ^ 2 - m_mu ^ 2) / (2 * m_pi) < 29.80 := by
  obtain ⟨a1, a2⟩ := m_pi_bar
  obtain ⟨b1, b2⟩ := m_mu_bar
  simp only at a1 a2 b1 b2
  have hp : 0 < m_pi := by linarith
  have hm : 0 < m_mu := by linarith
  have s1 : (139.57039 - 0.00018 : ℝ) ^ 2 ≤ m_pi ^ 2 := pow_le_pow_left₀ (by norm_num) a1 2
  have s2 : m_pi ^ 2 ≤ (139.57039 + 0.00018 : ℝ) ^ 2 := pow_le_pow_left₀ hp.le a2 2
  have t1 : (105.6583755 - 0.0000023 : ℝ) ^ 2 ≤ m_mu ^ 2 := pow_le_pow_left₀ (by norm_num) b1 2
  have t2 : m_mu ^ 2 ≤ (105.6583755 + 0.0000023 : ℝ) ^ 2 := pow_le_pow_left₀ hm.le b2 2
  have hd : 0 < 2 * m_pi := by linarith
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- Compton wavelength of the electron, `h/(m_e c)`, in metres. -/
theorem compton_wavelength :
    2.42630e-12 < h / (m_e * c) ∧ h / (m_e * c) < 2.42632e-12 := by
  obtain ⟨a1, a2⟩ := m_e_bar
  have hc : (0 : ℝ) < c := by norm_num [c]
  have hpos : 0 < m_e * c := mul_pos m_e_pos hc
  constructor
  · rw [lt_div_iff₀ hpos]
    have : m_e * c ≤ 9.1093837167e-31 * c := mul_le_mul_of_nonneg_right a2 hc.le
    norm_num [h, c] at this ⊢
    nlinarith
  · rw [div_lt_iff₀ hpos]
    have : 9.1093837111e-31 * c ≤ m_e * c := mul_le_mul_of_nonneg_right a1 hc.le
    norm_num [h, c] at this ⊢
    nlinarith

end WikiPhysics.FourMomentum
