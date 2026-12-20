import WikiPhysics.Basic

/-!
# History of general relativity — Mercury's perihelion

* Experimental axiom: anomalous perihelion advance of Mercury, 42.98 ± 0.04 arcsec per century.
* Theory: Δφ = 6πGM/(c²a(1−e²)) per orbit, times 36525/87.9691 orbits per century, converted to arcsec
  (× 648000/π). The factors of π cancel, so the prediction is the rational number
  6·648000·GM·N/(c²a(1−e²)) with GM⊙ = 1.32712440018e20 m³/s², a = 5.790905e10 m, e = 0.20563.
* Excluded: special relativity alone (one sixth of the GR value) and the 1913 Einstein–Grossmann
  value (about 18″), and Newtonian gravity with the planetary perturbations removed (0).
* Worked numbers: light deflection at the solar limb, 2·(2GM/c²)/R⊙ in radians times 206265, and the
  Pound–Rebka shift gh/c².
-/

namespace WikiPhysics.HistoryOfGeneralRelativity

axiom precession : ℝ
axiom precession_measured : (pm 42.98 0.04).mem precession

def grPrecession : ℚ :=
  6 * 648000 * 1.32712440018e20 * (36525 / 87.9691) /
    (299792458 ^ 2 * 5.790905e10 * (1 - 0.20563 ^ 2))

theorem gr_within_error_bar : (pm 42.98 0.04).mem ((grPrecession : ℚ) : ℝ) := by
  unfold grPrecession
  constructor <;> push_cast <;> norm_num

theorem special_relativity_excluded : ¬ (pm 42.98 0.04).mem (((grPrecession / 6 : ℚ)) : ℝ) := by
  unfold grPrecession
  rintro ⟨h, _⟩; push_cast at h; norm_num at h

theorem entwurf_excluded : ¬ (pm 42.98 0.04).mem (18 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem newton_excluded : ¬ (pm 42.98 0.04).mem (0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Prediction and measurement differ by less than 0.05″ per century. -/
theorem agreement : |precession - ((grPrecession : ℚ) : ℝ)| < 0.05 := by
  obtain ⟨h1, h2⟩ := precession_measured
  change (42.98:ℝ) - 0.04 ≤ precession at h1
  change precession ≤ (42.98:ℝ) + 0.04 at h2
  have g : (42.98 : ℝ) < ((grPrecession : ℚ) : ℝ) ∧ ((grPrecession : ℚ) : ℝ) < 42.99 := by
    unfold grPrecession; constructor <;> push_cast <;> norm_num
  rw [abs_lt]; constructor <;> linarith [g.1, g.2]

/-- Deflection at the solar limb: 4 · 1476.625 m / 6.957e8 m · 206265 between 1.75 and 1.752 arcsec. -/
theorem limb_deflection : (1.75 : ℝ) < 4 * 1476.625 / 6.957e8 * 206265 ∧
    (4 * 1476.625 / 6.957e8 * 206265 : ℝ) < 1.752 := by
  constructor <;> norm_num

/-- Pound–Rebka: 9.81 · 22.5 / c² is between 2.45 and 2.46 × 10⁻¹⁵. -/
theorem pound_rebka : (2.45e-15 : ℝ) < 9.81 * 22.5 / 299792458 ^ 2 ∧
    (9.81 * 22.5 / 299792458 ^ 2 : ℝ) < 2.46e-15 := by
  constructor <;> norm_num

end WikiPhysics.HistoryOfGeneralRelativity
