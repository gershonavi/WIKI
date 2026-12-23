import WikiPhysics.Basic

/-!
# Amplified spontaneous emission — ASE power, noise figure, why short-wavelength lasers are mirrorless

* Experimental axiom: Rydberg constant, CODATA 2018, R∞ = 10 973 731.568 160(21) m⁻¹.
* Propagated bar: the Lyman-α wavelength for infinite nuclear mass, λ = 4/(3R∞), lies in
  [121.50227, 121.50228] nm. With the Einstein relation A/B = 8πhν³/c³, the spontaneous rate per
  unit gain grows like ν³; between 1550 nm and this wavelength the factor (1550/λ)³ ≥ 2076, which
  is why vacuum-ultraviolet and X-ray lasers run as pure ASE ("mirrorless") sources. Propagation only.
* Theory (algebra): for a high-gain amplifier with population factor n_sp, the noise figure
  NF = 2 n_sp (G − 1)/G + 1/G equals 2 − 1/G when n_sp = 1 (3 dB quantum limit) and is at least 1;
  the ASE power per polarisation n_sp hν (G − 1) B for n_sp = 1.5, λ = 1550 nm, G = 1000,
  B = 12.5 GHz is ≈ 2.40 µW.
-/

namespace WikiPhysics.AmplifiedSpontaneousEmission

def codataRinf : Bar := ⟨10973731.568160 - 0.000021, 10973731.568160 + 0.000021⟩

axiom rydberg : ℝ
axiom rydberg_measured : codataRinf.mem rydberg

theorem lyman_alpha (R : ℝ) (hR : codataRinf.mem R) :
    (121.50227e-9 : ℝ) ≤ 4 / (3 * R) ∧ 4 / (3 * R) ≤ (121.50228e-9 : ℝ) := by
  obtain ⟨h1, h2⟩ := hR
  have h1' : (10973731.568160 - 0.000021 : ℝ) ≤ R := h1
  have h2' : R ≤ (10973731.568160 + 0.000021 : ℝ) := h2
  have hpos : (0 : ℝ) < 3 * R := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem nu_cubed_ratio : (2076 : ℝ) ≤ (1550 / 121.50228) ^ 3 := by norm_num

theorem noise_figure_ideal (G : ℝ) (hG : G ≠ 0) :
    2 * 1 * (G - 1) / G + 1 / G = 2 - 1 / G := by
  field_simp; ring

theorem noise_figure_at_least_one (n G : ℝ) (hn : 1 ≤ n) (hG : 1 ≤ G) :
    1 ≤ 2 * n * (G - 1) / G + 1 / G := by
  have hGpos : 0 < G := by linarith
  rw [← add_div, le_div_iff₀ hGpos]
  nlinarith

theorem edfa_ase_power :
    (2.40e-6 : ℝ) ≤ 1.5 * (6.62607015e-34 * 299792458 / 1550e-9) * 999 * 12.5e9 ∧
    1.5 * (6.62607015e-34 * 299792458 / 1550e-9) * 999 * 12.5e9 ≤ (2.41e-6 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.AmplifiedSpontaneousEmission
