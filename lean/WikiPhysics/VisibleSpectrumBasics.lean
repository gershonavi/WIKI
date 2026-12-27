import Mathlib

/-!
# Visible spectrum — הספקטרום הנראה

* `hc_value`: hc/e from the exact SI constants is between 1239.84 and 1239.85 eV·nm.
* `ends`: photon energies and frequencies at 380 and 750 nm; `octave`: 750/380 < 2.
* `green_photon`: 555 nm.
* `photons_per_second`: 1 W at 555 nm.
* `sun_peak`: Wien's law with b = 2.897772·10⁶ nm·K at 5772 K gives 502 nm; at 2700 K 1073 nm.
* `rayleigh`: (700/450)⁴ between 5.8 and 5.9.
* `grating`: first order of 600 lines/mm.
* `halpha_within_error_bar`: the Balmer formula for n = 3 agrees with the measured vacuum wavelength of H-alpha,
  656.46 nm, within ±0.02 nm. The bar is OURS; it covers the fine structure of the line, which the formula omits.
* `balmer_visible`: for n = 3, 4, 5, 6 the wavelengths lie between 380 and 750 nm.

The black-body fractions (44 %, 7 %) were computed numerically and are not checked here.
-/

namespace WikiPhysics.VisibleSpectrumBasics

noncomputable section

/-- h c / e in eV·nm -/
def hc : ℝ := 6.62607015e-34 * 299792458 / 1.602176634e-19 * 1e9

theorem hc_value : (1239.84 : ℝ) < hc ∧ hc < 1239.85 := by
  unfold hc; constructor <;> norm_num

theorem ends :
    (3.26 : ℝ) < 1239.84 / 380 ∧ (1239.84 : ℝ) / 380 < 3.27 ∧
      (1.65 : ℝ) < 1239.84 / 750 ∧ (1239.84 : ℝ) / 750 < 1.66 ∧
      (788 : ℝ) < 299792 / 380 ∧ (299792 : ℝ) / 380 < 789 ∧
      (399 : ℝ) < 299792 / 750 ∧ (299792 : ℝ) / 750 < 400 := by norm_num

theorem octave : (750 : ℝ) / 380 < 2 := by norm_num

theorem green_photon :
    (540 : ℝ) < 299792 / 555 ∧ (299792 : ℝ) / 555 < 541 ∧
      (2.23 : ℝ) < 1239.84 / 555 ∧ (1239.84 : ℝ) / 555 < 2.24 := by norm_num

theorem photons_per_second :
    (2.79e18 : ℝ) < 555e-9 / (6.62607015e-34 * 299792458) ∧
      555e-9 / (6.62607015e-34 * 299792458) < (2.80e18 : ℝ) := by
  constructor <;> norm_num

theorem sun_peak :
    (502 : ℝ) < 2.897772e6 / 5772 ∧ (2.897772e6 : ℝ) / 5772 < 503 ∧
      (1073 : ℝ) < 2.897772e6 / 2700 ∧ (2.897772e6 : ℝ) / 2700 < 1074 := by norm_num

theorem rayleigh : (5.8 : ℝ) < (700 / 450) ^ 4 ∧ ((700 : ℝ) / 450) ^ 4 < 5.9 := by norm_num

theorem grating : (600 : ℝ) / 1e6 * 400 = 0.24 ∧ (600 : ℝ) / 1e6 * 700 = 0.42 := by norm_num

/-- Balmer wavelength in nm, R_H = 0.01096775834 nm⁻¹ -/
def balmer (n : ℝ) : ℝ := 1 / (0.01096775834 * (1 / 4 - 1 / n ^ 2))

/-- measured vacuum wavelength of H-alpha, nm -/
axiom measuredHalpha : ℝ
axiom measuredHalpha_bar : |measuredHalpha - 656.46| ≤ 0.005

theorem halpha_within_error_bar : |balmer 3 - measuredHalpha| ≤ 0.02 := by
  have h := abs_le.mp measuredHalpha_bar
  have h1 : (656.469 : ℝ) < balmer 3 := by unfold balmer; norm_num
  have h2 : balmer 3 < 656.470 := by unfold balmer; norm_num
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem balmer_visible :
    balmer 3 < 750 ∧ (486 : ℝ) < balmer 4 ∧ balmer 4 < 487 ∧ (434 : ℝ) < balmer 5 ∧ balmer 5 < 435 ∧
      (410 : ℝ) < balmer 6 ∧ balmer 6 < 411 := by
  unfold balmer
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem two_photon : (1060 : ℝ) / 2 = 530 := by norm_num

end

end WikiPhysics.VisibleSpectrumBasics
