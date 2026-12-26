import WikiPhysics.Basic

/-!
# Raman spectroscopy — ספקטרוסקופיית ראמאן

Exact checks of the derivations in the article:
* `induced_dipole`: `(α₀ + α₁Q₀ cos ω_v t) E₀ cos ω₀ t = α₀E₀ cos ω₀t +
  (α₁Q₀E₀/2)[cos (ω₀−ω_v)t + cos (ω₀+ω_v)t]` (Rayleigh, Stokes and anti-Stokes lines);
* `anharmonic_fundamental`: for `G(v) = ω_e(v+½) − ω_e x_e (v+½)²`, `G(1) − G(0) = ω_e − 2ω_e x_e`;
* `rot_spacing`: rotational Raman lines `B(4J+6)` are spaced by `4B`; `n2_rot`: 6B and 4B for B = 1.998 cm⁻¹;
* `depol_le`, `depol_nonsym`: the depolarization ratio `3γ²/(45a² + 4γ²)` is at most 3/4, with
  equality when the isotropic part `a` vanishes;
* numbers: `si_stokes_wavelength` (532 nm laser, 520.7 cm⁻¹: λ_S ∈ (547.15, 547.16) nm),
  `si_boltzmann_exponent` (hc ν̃/(k T) at 295 K ∈ (2.539, 2.540)), `si_freq_factor`
  (((ν̃₀+ν̃)/(ν̃₀−ν̃))⁴ ∈ (1.248, 1.249)), `nu4_ratio` ((785/532)⁴ ∈ (4.74, 4.75)).

**Experimental axioms (our bars).**
* Silicon optical-phonon line `nuSi ∈ [520.2, 521.2]` cm⁻¹ (our bar around 520.7);
  `si_stokes_range`: the Stokes line of a 532 nm laser then lies in (547.1, 547.2) nm.
* N₂ vibrational Raman band origin `nuN2 ∈ [2329.0, 2331.0]` cm⁻¹ (our bar around 2329.9);
  `n2_within_error_bar`: the anharmonic-oscillator value ω_e − 2ω_e x_e with the spectroscopic
  constants ω_e = 2358.57, ω_e x_e = 14.324 cm⁻¹ (inputs, themselves fitted to spectra) lies inside.
-/

namespace WikiPhysics.RamanSpectroscopy

noncomputable section

theorem induced_dipole (α₀ α₁ Q₀ E₀ ω₀ ωv t : ℝ) :
    (α₀ + α₁ * Q₀ * Real.cos (ωv * t)) * (E₀ * Real.cos (ω₀ * t)) =
      α₀ * E₀ * Real.cos (ω₀ * t) +
        α₁ * Q₀ * E₀ / 2 * (Real.cos ((ω₀ - ωv) * t) + Real.cos ((ω₀ + ωv) * t)) := by
  rw [show (ω₀ - ωv) * t = ω₀ * t - ωv * t by ring, show (ω₀ + ωv) * t = ω₀ * t + ωv * t by ring,
    Real.cos_sub, Real.cos_add]
  ring

def G (we wexe v : ℝ) : ℝ := we * (v + 1 / 2) - wexe * (v + 1 / 2) ^ 2

theorem anharmonic_fundamental (we wexe : ℝ) : G we wexe 1 - G we wexe 0 = we - 2 * wexe := by
  unfold G
  ring

theorem rot_spacing (B J : ℝ) : B * (4 * (J + 1) + 6) - B * (4 * J + 6) = 4 * B := by ring

theorem n2_rot : (1.998 : ℝ) * (4 * 0 + 6) = 11.988 ∧ 4 * (1.998 : ℝ) = 7.992 := by norm_num

theorem depol_le (a g : ℝ) (hg : g ≠ 0) : 3 * g ^ 2 / (45 * a ^ 2 + 4 * g ^ 2) ≤ 3 / 4 := by
  have hg2 : 0 < g ^ 2 := lt_of_le_of_ne (sq_nonneg g) (Ne.symm (pow_ne_zero 2 hg))
  have hD : 0 < 45 * a ^ 2 + 4 * g ^ 2 := by nlinarith [sq_nonneg a]
  rw [div_le_iff₀ hD]
  nlinarith [sq_nonneg a]

theorem depol_nonsym (g : ℝ) (hg : g ≠ 0) : 3 * g ^ 2 / (45 * (0 : ℝ) ^ 2 + 4 * g ^ 2) = 3 / 4 := by
  rw [show (45 : ℝ) * 0 ^ 2 + 4 * g ^ 2 = 4 * g ^ 2 by ring]
  first | (field_simp; ring) | field_simp

/-- Stokes wavelength in nm for a 532 nm laser and a shift `nu` in cm⁻¹. -/
def lamS (nu : ℝ) : ℝ := 1e7 / (1e7 / 532 - nu)

theorem si_stokes_wavelength : (547.15 : ℝ) < lamS 520.7 ∧ lamS 520.7 < 547.16 := by
  unfold lamS
  norm_num

theorem si_boltzmann_exponent :
    (2.539 : ℝ) < h * c * 100 * 520.7 / (kB * 295) ∧ h * c * 100 * 520.7 / (kB * 295) < 2.540 := by
  unfold h c kB
  norm_num

theorem si_freq_factor :
    (1.248 : ℝ) < ((1e7 / 532 + 520.7) / (1e7 / 532 - 520.7)) ^ 4 ∧
    ((1e7 / 532 + 520.7) / (1e7 / 532 - 520.7)) ^ 4 < (1.249 : ℝ) := by
  norm_num

theorem nu4_ratio : (4.74 : ℝ) < ((785 : ℝ) / 532) ^ 4 ∧ ((785 : ℝ) / 532) ^ 4 < 4.75 := by
  norm_num

/-- Measured silicon optical-phonon Raman shift (cm⁻¹). -/
axiom nuSi : ℝ
/-- Our bar around 520.7 cm⁻¹. -/
axiom nuSi_bar : (520.2 : ℝ) ≤ nuSi ∧ nuSi ≤ 521.2

theorem si_stokes_range : (547.1 : ℝ) < lamS nuSi ∧ lamS nuSi < 547.2 := by
  obtain ⟨n1, n2⟩ := nuSi_bar
  have hD : 0 < 1e7 / 532 - nuSi := by
    have : (521.2 : ℝ) < 1e7 / 532 := by norm_num
    linarith
  unfold lamS
  constructor
  · rw [lt_div_iff₀ hD]
    have : (547.1 : ℝ) * (1e7 / 532 - 520.2) < 1e7 := by norm_num
    nlinarith
  · rw [div_lt_iff₀ hD]
    have : (1e7 : ℝ) < 547.2 * (1e7 / 532 - 521.2) := by norm_num
    nlinarith

/-- Measured N₂ vibrational Raman band origin (cm⁻¹). -/
axiom nuN2 : ℝ
/-- Our bar around 2329.9 cm⁻¹. -/
axiom nuN2_bar : (2329.0 : ℝ) ≤ nuN2 ∧ nuN2 ≤ 2331.0

theorem n2_within_error_bar :
    (2329.0 : ℝ) ≤ G 2358.57 14.324 1 - G 2358.57 14.324 0 ∧
    G 2358.57 14.324 1 - G 2358.57 14.324 0 ≤ 2331.0 := by
  rw [anharmonic_fundamental]
  norm_num

end

end WikiPhysics.RamanSpectroscopy
