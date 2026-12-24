import WikiPhysics.Basic

/-!
# Biexciton — binding energy, luminescence line and two-photon resonance

E_XX = 2E_X − E_b. A biexciton decays into an exciton and a photon of energy E_XX − E_X = E_X − E_b,
and two equal photons reach the biexciton state when each has E_XX/2 = E_X − E_b/2.

* Experimental axiom: the bulk CuCl biexciton binding energy, 32.2 meV, with *our* bar ± 2 meV
  (reported values cluster at 32–34 meV; a few older papers give 42 meV, which this bar leaves out).
  The CuCl transverse exciton energy E_X = 3.2022 eV is taken as given.
* `m_line`: the biexciton luminescence (M) line E_X − E_b lies between 3.167 and 3.173 eV.
* `two_photon`: the two-photon resonance E_XX/2 lies between 3.185 and 3.188 eV.
* `fit_bulk_within_error_bar`: the bulk constant 33 meV of the quantum-dot fit
  78/a² + 52/a + 33 lies in the bar. This is a consistency check of the fit with bulk data.
* `dot_fit`: the fit gives 78.5, 59, 46.52 and 38.98 meV at a = 2, 3, 5 and 10 nm.
* `reduced_mass_ratio`: μ/M = m_e m_h/(m_e + m_h)² = σ/(1 + σ)² with σ = m_e/m_h, the
  coefficient in the dimensionless Hamiltonian (2μ/M in front of ∇_r²).
* `limits`: in exciton Rydbergs, Ps₂ (σ = 1) is bound by 0.435/6.803 ≈ 0.064 and H₂ (σ → 0) by
  4.747/13.606 ≈ 0.349; `cucl_ratio` shows the CuCl value E_b/Ry* (Ry* = 190–197 meV) is between them.
* `gate_time`: with E_b = 2.5 meV, ħ/E_b = 0.6582/2.5 ps ≈ 0.26 ps.
-/

namespace WikiPhysics.Biexciton

def EX : ℝ := 3.2022

def barEb : Bar := pm 0.0322 0.002
axiom Eb : ℝ
axiom Eb_measured : barEb.mem Eb

theorem m_line (b : ℝ) (hb : barEb.mem b) : 3.167 < EX - b ∧ EX - b < 3.173 := by
  obtain ⟨h1, h2⟩ := hb
  norm_num [barEb, pm] at h1 h2
  unfold EX; constructor <;> linarith

theorem two_photon (b : ℝ) (hb : barEb.mem b) :
    3.185 < (2 * EX - b) / 2 ∧ (2 * EX - b) / 2 < 3.188 := by
  obtain ⟨h1, h2⟩ := hb
  norm_num [barEb, pm] at h1 h2
  unfold EX; constructor <;> linarith

theorem fit_bulk_within_error_bar : barEb.mem 0.033 := by
  constructor <;> norm_num [barEb, pm]

noncomputable def fit (a : ℝ) : ℝ := 78 / a ^ 2 + 52 / a + 33

theorem dot_fit : fit 2 = 78.5 ∧ fit 3 = 59 ∧ fit 5 = 46.52 ∧ fit 10 = 38.98 := by
  unfold fit; norm_num

theorem reduced_mass_ratio (me mh : ℝ) (he : 0 < me) (hh : 0 < mh) :
    (me * mh / (me + mh)) / (me + mh) = (me / mh) / (1 + me / mh) ^ 2 := by
  have h1 : me + mh ≠ 0 := by positivity
  have h2 : mh ≠ 0 := hh.ne'
  field_simp
  ring

theorem limits :
    (0.063 : ℝ) < 0.435 / 6.803 ∧ (0.435 : ℝ) / 6.803 < 0.065 ∧
    (0.348 : ℝ) < 4.747 / 13.606 ∧ (4.747 : ℝ) / 13.606 < 0.350 := by norm_num

theorem cucl_ratio (b R : ℝ) (hb : barEb.mem b) (hR1 : 0.190 ≤ R) (hR2 : R ≤ 0.197) :
    0.065 < b / R ∧ b / R < 0.348 := by
  obtain ⟨h1, h2⟩ := hb
  norm_num [barEb, pm] at h1 h2
  have hR : 0 < R := by linarith
  constructor
  · rw [lt_div_iff₀ hR]; nlinarith
  · rw [div_lt_iff₀ hR]; nlinarith

theorem gate_time : (0.26 : ℝ) < 0.6582 / 2.5 ∧ (0.6582 : ℝ) / 2.5 < 0.27 := by norm_num

end WikiPhysics.Biexciton
