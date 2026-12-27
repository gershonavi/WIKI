import Mathlib

/-!
# Magnesium diboride — מגנזיום דיבוריד

* `cell_volume`: (√3/2)a²c lies between 29.0 and 29.1 Å³.
* `density`: 45.93 u per cell gives 2.61 to 2.64 g/cm³ (using the volume bounds).
* `mcmillan_exponent`: 1.04·1.87/(0.87 − 0.1·1.5394) lies between 2.71 and 2.72.
* `bcs_ratio_sigma`, `bcs_ratio_pi`: 2Δ/kT_c is above 3.53 for σ and below it for π.
* `kappa_pi`, `kappa_sigma`: κ below and above 1/√2, through squares.
* `coherence_ab`: Φ₀/(2π·3 T) lies between 10.4² and 10.5² nm².
* `isotope_exponent_not_zero`, `isotope_exponent_below_half`: from the measured α.
* `Tc_shift_within_error_bar`: exponent 1/4, inside the bar, predicts a T_c of 40.1 to 40.2 K for boron-10.

Experimental axiom: boron isotope exponent α = 0.26 ± 0.03 (Bud'ko et al., PRL 2001, published bar,
quoted from memory). Gaps, lattice constants and critical fields are rounded inputs without bars.
The value T_c ≈ 38.6 K from the McMillan formula rests on estimated λ, μ* and phonon energy.
-/

namespace WikiPhysics.MagnesiumDiboride

noncomputable section

open Real

theorem sqrt3_bounds : (1.732 : ℝ) < √3 ∧ √3 < (1.7321 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

def Vcell : ℝ := √3 / 2 * 3.086 ^ 2 * 3.524

theorem cell_volume : (29.0 : ℝ) < Vcell ∧ Vcell < (29.1 : ℝ) := by
  obtain ⟨a, b⟩ := sqrt3_bounds
  unfold Vcell
  constructor <;> nlinarith

/-- 1 u = 1.66054 g/cm³ · Å³ -/
theorem density : (2.61 : ℝ) < 45.93 * 1.66054 / Vcell ∧ 45.93 * 1.66054 / Vcell < (2.64 : ℝ) := by
  obtain ⟨a, b⟩ := cell_volume
  have p : 0 < Vcell := by linarith
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem mcmillan_exponent :
    (2.71 : ℝ) < 1.04 * (1 + 0.87) / (0.87 - 0.1 * (1 + 0.62 * 0.87)) ∧
    1.04 * (1 + 0.87) / (0.87 - 0.1 * (1 + 0.62 * 0.87)) < (2.72 : ℝ) := by
  constructor <;> norm_num

/-- k T_c in meV for 39 K -/
def kTc : ℝ := 0.0861733 * 39

theorem bcs_ratio_sigma : (3.53 : ℝ) < 2 * 7.1 / kTc := by unfold kTc; norm_num

theorem bcs_ratio_pi : 2 * 2.2 / kTc < (3.53 : ℝ) := by unfold kTc; norm_num

/-- κ² < 1/2: type I behaviour -/
theorem kappa_pi : (33.6 / 51 : ℝ) ^ 2 < 1 / 2 := by norm_num

/-- κ² > 1/2: type II behaviour -/
theorem kappa_sigma : (1 : ℝ) / 2 < (47.8 / 13) ^ 2 := by norm_num

/-- ξ_ab² in nm², with Φ₀ = 2067.83 T nm² -/
theorem coherence_ab : (10.4 : ℝ) ^ 2 < 2067.83 / (2 * π * 3) ∧
    2067.83 / (2 * π * 3) < (10.5 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h0 : 0 < 2 * π * 3 := by positivity
  constructor
  · rw [lt_div_iff₀ h0]; norm_num; linarith
  · rw [div_lt_iff₀ h0]; norm_num; linarith

axiom alphaB : ℝ
/-- boron isotope exponent: 0.26 ± 0.03 -/
axiom alphaB_bar : |alphaB - 0.26| ≤ 0.03

/-- boron vibrations take part in the pairing -/
theorem isotope_exponent_not_zero : alphaB ≠ 0 := by
  intro h
  have := (abs_le.mp alphaB_bar).1
  rw [h] at this; norm_num at this

/-- the ideal value 1/2 is excluded -/
theorem isotope_exponent_below_half : alphaB < 1 / 2 := by
  have := (abs_le.mp alphaB_bar).2
  linarith

/-- for exponent 1/4: 39.2·(11.009/10.013)^(1/4) lies between 40.1 and 40.2, by fourth powers -/
theorem Tc_shift_within_error_bar :
    (40.1 / 39.2 : ℝ) ^ 4 < 11.009 / 10.013 ∧ (11.009 / 10.013 : ℝ) < (40.2 / 39.2) ^ 4 := by
  constructor <;> norm_num

end

end WikiPhysics.MagnesiumDiboride
