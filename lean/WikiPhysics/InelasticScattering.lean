import WikiPhysics.Basic

/-!
# Inelastic scattering

Checks for the Hebrew article "פיזור לא אלסטי":

* Compton kinematics: energy and momentum conservation for a photon (energy k) on an electron at rest
  (mass m, units c = 1) give `k k' (1 − cos θ) = m (k − k')`, i.e. `1/k' − 1/k = (1 − cos θ)/m`;
* a free electron cannot *absorb* a photon (the invariant mass would change), but it can scatter one —
  the Compton formula above is exactly the free-electron case;
* the Compton wavelength `h/(mₑc)` lies inside the CODATA 2022 error bar;
* threshold for inelastic excitation of a level ΔE in a target of mass M at rest by a projectile of mass m
  (non-relativistic): only `M/(m+M)` of the lab energy is available, so `E_th = ΔE (m+M)/M`;
  for neutrons on ¹²C (4.439 MeV level) this is 4.80–4.81 MeV;
* Franck–Hertz: the mercury 6s6p ³P₁ level (39 412.300 cm⁻¹) lies at 4.88–4.89 eV, inside the 4.9 ± 0.1 V
  spacing that Franck and Hertz measured in 1914; the electron–mercury mass ratio raises the threshold by
  less than 2×10⁻⁵ eV;
* Raman: for the 459 cm⁻¹ line of CCl₄ at 300 K, `hcν̃/k_BT` is 2.20–2.21;
* inverse Compton (Thomson limit): mean boost `(4/3)γ²`; a γ = 10⁴ electron turns a 6.34×10⁻⁴ eV CMB
  photon into about 84.5 keV.
-/

namespace WikiPhysics.InelasticScattering

/-- Electron mass, kg (CODATA 2022). -/
def me : ℝ := 9.1093837139e-31

/-- Compton kinematics: from energy conservation `Ee = k + m − k'` and the invariant
`Ee² = |p_e|² + m²` with `|p_e|² = k² + k'² − 2kk' cos θ`. -/
theorem compton_kinematics (k k' m Ee cθ : ℝ) (hE : Ee = k + m - k')
    (hp : Ee ^ 2 = k ^ 2 + k' ^ 2 - 2 * k * k' * cθ + m ^ 2) :
    k * k' * (1 - cθ) = m * (k - k') := by
  subst hE
  linear_combination (-1 / 2 : ℝ) * hp

theorem compton_shift (k k' m cθ : ℝ) (hk : 0 < k) (hk' : 0 < k') (hm : 0 < m)
    (h : k * k' * (1 - cθ) = m * (k - k')) :
    1 / k' - 1 / k = (1 - cθ) / m := by
  have e1 : 1 / k' - 1 / k = (k - k') / (k * k') := by
    field_simp
  rw [e1, div_eq_div_iff (by positivity) hm.ne']
  linear_combination -h

/-- A photon of energy k > 0 absorbed by an electron at rest would leave a body of energy k + m and
momentum k, whose invariant mass is not m: a free electron cannot absorb a photon. -/
theorem no_free_absorption (k m : ℝ) (hk : 0 < k) (hm : 0 < m) : (k + m) ^ 2 - k ^ 2 ≠ m ^ 2 := by
  intro h
  nlinarith

noncomputable def comptonWavelength : ℝ := h / (me * c)

theorem compton_wavelength_within_error_bar :
    (pm 2.42631023538e-12 0.00000000076e-12).mem comptonWavelength := by
  simp only [pm, Bar.mem, comptonWavelength, h, me, c]
  constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_le_iff₀ (by norm_num)]; norm_num

/-- Fraction of the lab kinetic energy available in the centre-of-mass frame. -/
noncomputable def available (m M E : ℝ) : ℝ := M / (m + M) * E

theorem threshold (m M dE : ℝ) (hm : 0 < m) (hM : 0 < M) :
    available m M (dE * (m + M) / M) = dE := by
  unfold available
  have h1 : m + M ≠ 0 := by positivity
  have h2 : M ≠ 0 := hM.ne'
  field_simp

theorem neutron_carbon : 4.80 < (4.439 : ℝ) * (1 + 12) / 12 ∧ (4.439 : ℝ) * (1 + 12) / 12 < 4.81 := by
  constructor <;> norm_num

/-- Energy of the mercury 6s6p ³P₁ level, eV, from its wavenumber 39 412.300 cm⁻¹. -/
noncomputable def hgLevel : ℝ := h * c * 3941230.0 / e

/-- Franck and Hertz (1914): spacing of the current minima, 4.9 V. -/
axiom franckHertz : ℝ
axiom franckHertz_bar : (pm 4.9 0.1).mem franckHertz

theorem hg_level_bounds : 4.88 < hgLevel ∧ hgLevel < 4.89 := by
  simp only [hgLevel, h, c, e]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem hg_level_within_error_bar : (pm 4.9 0.1).mem hgLevel := by
  obtain ⟨h1, h2⟩ := hg_level_bounds
  simp only [pm, Bar.mem]
  constructor <;> linarith

/-- The recoil correction `ΔE · m/M` for an electron on mercury (m/M < 2.8×10⁻⁶) is below 2×10⁻⁵ eV. -/
theorem hg_recoil (dE r : ℝ) (hd : 0 < dE) (hd' : dE < 4.89) (hr : 0 < r) (hr' : r < 2.8e-6) :
    dE * r < 2e-5 := by
  nlinarith

theorem raman_ccl4 :
    2.20 < h * c * 45900 / (kB * 300) ∧ h * c * 45900 / (kB * 300) < 2.21 := by
  simp only [h, c, kB]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem inverse_compton_cmb :
    84000 < (4 / 3 : ℝ) * (10 ^ 4) ^ 2 * 6.34e-4 ∧ (4 / 3 : ℝ) * (10 ^ 4) ^ 2 * 6.34e-4 < 85000 := by
  constructor <;> norm_num

end WikiPhysics.InelasticScattering
