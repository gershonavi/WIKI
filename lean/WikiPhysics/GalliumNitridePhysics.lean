import Mathlib

/-!
# Gallium nitride — גליום ניטריד

* `on_resistance`: with W = 2V/E and N = εE/(eW), W/(eμN) = 4V²/(εμE³).
* `switch_silicon`, `switch_gan`: 650 V gives about 43 and 0.039 mΩ·cm² (ideal limit), a ratio above 1000.
* `density_within_error_bar`: two formula units in a cell of volume (√3/2)a²c agree with the measured density
  (axiom: 6.1 ± 0.1 g/cm³, OUR bar) within 0.12.
* `gap_wavelength`, `indium_fraction`: 365 nm for 3.4 eV; x = 0.166 gives a gap of 2.755 eV (450 nm).
* `sheet_density`, `sheet_resistance`, `holes`, `johnson`: the remaining numbers. Material constants are rounded literature values.
-/

namespace WikiPhysics.GalliumNitridePhysics

noncomputable section

theorem on_resistance (V E ε μ e : ℝ) (hV : V ≠ 0) (hE : E ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) (he : e ≠ 0) :
    (2 * V / E) / (e * μ * (ε * E / (e * (2 * V / E)))) = 4 * V ^ 2 / (ε * μ * E ^ 3) := by
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

def ron (V ε μ E : ℝ) : ℝ := 4 * V ^ 2 / (ε * 8.854e-14 * μ * E ^ 3) * 1000

theorem switch_silicon : 43 < ron 650 11.7 1400 0.3e6 ∧ ron 650 11.7 1400 0.3e6 < 43.5 := by
  unfold ron; constructor <;> norm_num

theorem switch_gan : 0.039 < ron 650 9 1500 3.3e6 ∧ ron 650 9 1500 3.3e6 < 0.04 := by
  unfold ron; constructor <;> norm_num

theorem advantage : 1000 * ron 650 9 1500 3.3e6 < ron 650 11.7 1400 0.3e6 := by
  linarith [switch_silicon.1, switch_gan.2]

/-- density in g/cm³ from the lattice constants in 10⁻⁷ cm -/
def latticeDensity : ℝ := 2 * 83.73 / 6.02214076e23 / (Real.sqrt 3 / 2 * 0.3189e-7 ^ 2 * 0.5186e-7)

axiom measuredDensity : ℝ
axiom measuredDensity_bar : |measuredDensity - 6.1| ≤ 0.1

theorem density_within_error_bar : |latticeDensity - measuredDensity| ≤ 0.12 := by
  have h := abs_le.mp measuredDensity_bar
  have s1 : (1.732 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : Real.sqrt 3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s0 : 0 < Real.sqrt 3 := by linarith
  have h1 : (6.08 : ℝ) < latticeDensity := by
    unfold latticeDensity
    rw [lt_div_iff₀ (by positivity)]
    norm_num; linarith
  have h2 : latticeDensity < (6.10 : ℝ) := by
    unfold latticeDensity
    rw [div_lt_iff₀ (by positivity)]
    norm_num; linarith
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem gap_wavelength : (364 : ℝ) < 1239.84 / 3.4 ∧ (1239.84 : ℝ) / 3.4 < 365 := by constructor <;> norm_num

theorem indium_fraction : |(0.7 : ℝ) * 0.166 + 3.4 * (1 - 0.166) - 1.43 * 0.166 * (1 - 0.166) - 2.755| < 0.002 := by
  rw [abs_lt]; constructor <;> norm_num

theorem sheet_density : (9.9e16 : ℝ) < 0.016 / 1.602e-19 ∧ (0.016 : ℝ) / 1.602e-19 < 1.0e17 := by constructor <;> norm_num

theorem sheet_resistance : (416 : ℝ) < 1 / (1.602e-19 * 1e13 * 1500) ∧ (1 : ℝ) / (1.602e-19 * 1e13 * 1500) < 417 := by
  constructor <;> norm_num

/-- p²/(N − p) = 7·10¹⁵ at p = 2.6·10¹⁷, N = 10¹⁹, within 1 % -/
theorem holes : (6.9e15 : ℝ) < 2.6e17 ^ 2 / (1e19 - 2.6e17) ∧ (2.6e17 : ℝ) ^ 2 / (1e19 - 2.6e17) < 7.0e15 := by
  constructor <;> norm_num

theorem johnson : (3.3 : ℝ) * 2.5 / (0.3 * 1) = 27.5 := by norm_num

end

end WikiPhysics.GalliumNitridePhysics
