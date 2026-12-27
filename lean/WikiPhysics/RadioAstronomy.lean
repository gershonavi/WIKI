import WikiPhysics.Basic

/-!
# Radio astronomy — רדיו-אסטרונומיה

* `correlator`: cos A cos(A − φ) = ½(cos φ + cos(2A − φ)), the identity behind the two-element interferometer.
* `received_power`, `antenna_temperature`, `radiometer`: the worked numbers for a 1 Jy source and a 100 m dish.
* `baselines`: 27 antennas give 351 pairs; `sidereal_day`: 23 h 56 min.
* `synchrotron_index`: 1 − p/2 − 1/2 = −(p − 1)/2, and −0.7 for p = 2.4.
* `doppler_21cm`, `crab_delay`, `resolution_100m`: worked numbers.

**Experimental axiom**: the excess antenna temperature of Penzias and Wilson (1965), 3.5 ± 1.0 K (published bar).
`cmb_within_error_bar`: the modern value 2.7255 K lies in the bar; `no_background_excluded`: zero does not.

**Not checked:** the time average, the Fourier inversion of visibilities, the single-electron synchrotron spectrum.
-/

namespace WikiPhysics.RadioAstronomy

noncomputable section

theorem correlator (A φ : ℝ) : Real.cos A * Real.cos (A - φ) = (Real.cos φ + Real.cos (2 * A - φ)) / 2 := by
  have h1 : 2 * A - φ = A + (A - φ) := by ring
  have h2 : Real.cos φ = Real.cos (A - (A - φ)) := by congr 1; ring
  rw [h1, h2, Real.cos_sub A (A - φ), Real.cos_add A (A - φ)]; ring

theorem received_power : (1 / 2 : ℝ) * 1e-26 * 5500 * 1e8 = 2.75e-15 := by norm_num

theorem antenna_temperature : |1e-26 * 5500 / (2 * kB) - 1.992| < 0.001 := by
  unfold kB; rw [abs_lt]; constructor <;> norm_num

theorem radiometer : 20 / Real.sqrt (1e8 * 1) = 0.002 := by
  rw [show (1e8 * 1 : ℝ) = (1e4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

theorem baselines : 27 * 26 / 2 = 351 := by norm_num

theorem sidereal_day : |(24 * 365.25 / 366.25 - 23) * 60 - (56.07 : ℝ)| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

theorem synchrotron_index (p : ℝ) : 1 - p / 2 - 1 / 2 = -((p - 1) / 2) := by ring

theorem synchrotron_24 : -((2.4 - 1) / 2) = (-0.7 : ℝ) := by norm_num

theorem doppler_21cm : |1420.406 * 220 / 299792.458 - (1.042 : ℝ)| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem crab_delay : |4.149 * 56.8 * (1 / 0.4 ^ 2 - 1 / 1.4 ^ 2) - (1353 : ℝ)| < 1 := by
  rw [abs_lt]; constructor <;> norm_num

/-- 1.22 λ/D for 21 cm and 100 m, in arcminutes (206265″ per radian) -/
theorem resolution_100m : |1.22 * 0.21 / 100 * 206265 / 60 - (8.81 : ℝ)| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

axiom T_PW : ℝ
/-- Penzias and Wilson 1965: 3.5 ± 1.0 K -/
axiom T_PW_bar : (pm 3.5 1.0).mem T_PW

theorem cmb_within_error_bar : (pm 3.5 1.0).mem 2.7255 := by constructor <;> norm_num [pm]

theorem no_background_excluded : 0 < T_PW := by
  obtain ⟨a, _⟩ := T_PW_bar
  have h : (0 : ℝ) < 3.5 - 1.0 := by norm_num
  exact lt_of_lt_of_le h a

end

end WikiPhysics.RadioAstronomy
