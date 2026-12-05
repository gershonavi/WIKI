import WikiPhysics.Basic
import WikiPhysics.HydrogenSeries

/-!
# Hydrogen-alpha

Checks for the Hebrew article "H-אלפא":

* the Bohr wavelength in vacuum, `36/(5R_H)`, is 656.469–656.471 nm, and in air (n = 1.000277)
  656.287–656.290 nm; the photon energy `hc/λ` is 1.888–1.889 eV;
* exciting n = 1 → 3 needs `13.6057·(8/9) = 12.09 eV`, against 13.61 eV to ionise;
* a prominence moving at 100 km/s shifts the line by `λv/c` = 0.219 nm, three times a 0.07 nm passband;
* the thermal Doppler width (FWHM) at 10⁴ K, `λ√(8kT ln2/(m_H c²))`, is about 0.047 nm;
* an etalon with a 0.2 mm gap has free spectral range `λ²/2d` = 1.08 nm, and tilting by θ shifts the
  passband by `λ(1 − cos θ) ≤ λθ²/2`;
* the measured air wavelength 656.281 nm (an axiom, 0.01 nm window for the unresolved fine structure)
  contains the Bohr value.
-/

namespace WikiPhysics.HydrogenAlpha

open WikiPhysics WikiPhysics.HydrogenSeries

theorem h_alpha_air_tight : (656.287 : ℝ) < 1e9 / (RH * (1 / 4 - 1 / 9)) / 1.000277 ∧
    1e9 / (RH * (1 / 4 - 1 / 9)) / 1.000277 < 656.290 := by
  obtain ⟨h1, h2⟩ := h_alpha
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem photon_energy : (1.888 : ℝ) < 1239.84198 / 656.47 ∧ 1239.84198 / 656.47 < (1.889 : ℝ) := by norm_num

theorem excite_three : (12.09 : ℝ) < 13.6057 * (1 - 1 / 9) ∧ 13.6057 * (1 - 1 / 9) < (12.10 : ℝ) := by norm_num

theorem doppler_100 : (0.218 : ℝ) < 656.28 * 100e3 / 299792458 ∧ 656.28 * 100e3 / 299792458 < (0.220 : ℝ) ∧
    3 * (0.07 : ℝ) < 656.28 * 100e3 / 299792458 := by
  norm_num

/-- `(FWHM/λ)² = 8 kT ln2/(m c²)`; with ln 2 ∈ (0.693, 0.694), T = 10⁴ K: width between 0.0465 and 0.0470 nm. -/
theorem thermal_width (w l2 : ℝ) (hl1 : 0.693 < l2) (hl2 : l2 < 0.694) (hw : 0 < w)
    (h : (w / 656.28) ^ 2 = 8 * 1.380649e-23 * 1e4 * l2 / (1.6735575e-27 * 299792458 ^ 2)) :
    0.0465 < w ∧ w < 0.0470 := by
  have key : w ^ 2 = 656.28 ^ 2 * (8 * 1.380649e-23 * 1e4 * l2 / (1.6735575e-27 * 299792458 ^ 2)) := by
    rw [← h]; field_simp
  have b1 : (0.0465 : ℝ) ^ 2 < w ^ 2 := by rw [key]; norm_num; linarith
  have b2 : w ^ 2 < (0.0470 : ℝ) ^ 2 := by rw [key]; norm_num; linarith
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hw.le b1, lt_of_pow_lt_pow_left₀ 2 (by norm_num) b2⟩

theorem log_two_bounds : (0.693 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.694 := by
  constructor
  · have := Real.log_two_gt_d9; linarith
  · have := Real.log_two_lt_d9; linarith

theorem free_spectral_range : (1.07 : ℝ) < 656.28 ^ 2 / (2 * 0.2e6) ∧ 656.28 ^ 2 / (2 * (0.2e6 : ℝ)) < 1.08 := by
  norm_num

/-- Tilt tuning never exceeds the small-angle estimate `λθ²/2`. -/
theorem tilt_shift (lam θ : ℝ) (hl : 0 ≤ lam) : lam * (1 - Real.cos θ) ≤ lam * (θ ^ 2 / 2) := by
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  nlinarith

/-- Measured H-alpha wavelength in air (nm), Allen's Astrophysical Quantities. -/
axiom ha_meas : ℝ
axiom ha_meas_bar : (pm 656.281 0.01).mem ha_meas

theorem h_alpha_within_error_bar : (pm 656.281 0.01).mem (1e9 / (RH * (1 / 4 - 1 / 9)) / 1.000277) := by
  obtain ⟨h1, h2⟩ := h_alpha_air_tight
  simp only [pm, Bar.mem]
  constructor <;> linarith

end WikiPhysics.HydrogenAlpha
