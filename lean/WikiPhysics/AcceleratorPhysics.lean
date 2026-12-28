import WikiPhysics.Basic

/-!
# Accelerator physics (פיזיקת מאיצים)

Exact statements:
* `fodo_trace`: thin lens, drift, opposite lens, drift: the trace of the cell map is `2 - L²/f²`;
* `half_angle`: `cos μ = 1 - L²/(2f²)` agrees with `sin(μ/2) = L/(2f)`;
* `closed_orbit`: one kick in a ring whose turn is a rotation gives `x (2 - 2 cos φ) = β θ sin φ`;
* `space_charge`: electric minus magnetic force is `E/γ²`; `compaction`: fixed orbit length.

Experiment (axiom with a published bar):
* `kappa`: tidal coefficient of the LEP beam energy, -0.86 ± 0.08 ppm per µgal (Arnaudon et al., CERN, 1994-95).
* `tide_within_error_bar`: the value -0.9 expected from tide tables and the momentum compaction 1.86e-4 lies in the bar.

LHC numbers (cell 106.9 m, 90 degrees, tune 64.31, design luminosity inputs) are design values, not measurements.
Not checked: the chromaticity formula, the Gaussian overlap factor 4π σx σy, the value of tan(0.31π).
-/

namespace WikiPhysics.AcceleratorPhysics

noncomputable section

/-- drift of length `L` -/
def drift (L : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (v.1 + L * v.2, v.2)
/-- thin lens with focal length `1/k` -/
def lens (k : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (v.1, v.2 - k * v.1)
def cell (L k : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := drift L (lens (-k) (drift L (lens k v)))

theorem fodo_trace (L k : ℝ) : (cell L k (1, 0)).1 + (cell L k (0, 1)).2 = 2 - L ^ 2 * k ^ 2 := by
  simp only [cell, drift, lens]; ring

theorem half_angle (m L f : ℝ) (h : Real.sin (m / 2) = L / (2 * f)) :
    Real.cos m = 1 - L ^ 2 / (2 * f ^ 2) := by
  have h1 : Real.cos m = 1 - 2 * Real.sin (m / 2) ^ 2 := by
    have := Real.cos_two_mul (m / 2)
    have h2 := Real.sin_sq_add_cos_sq (m / 2)
    have h3 : 2 * (m / 2) = m := by ring
    rw [h3] at this
    linarith
  rw [h1, h, div_pow, mul_pow]
  ring

theorem closed_orbit (x P b c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (h1 : x * (1 - c) = P * s)
    (h2 : P * (1 - c) = b - x * s) : x * (2 - 2 * c) = b * s := by
  linear_combination (1 - c) * h1 + s * h2 - x * hcs

theorem space_charge (E v c : ℝ) : E - v * (v * E / c ^ 2) = E * (1 - v ^ 2 / c ^ 2) := by ring

theorem compaction (strain a d : ℝ) (ha : a ≠ 0) (h : a * d + strain = 0) : d = -(1 / a) * strain := by
  field_simp
  linarith

/-! ## Numbers of the LHC -/

/-- `f = L / √2` for 90 degrees: `f² = L²/2` -/
theorem lhc_focal : (37.7 : ℝ) ^ 2 < 53.45 ^ 2 / 2 ∧ (53.45 ^ 2 / 2 : ℝ) < (37.9 : ℝ) ^ 2 := by norm_num

theorem lhc_width : (0.30e-3 : ℝ) ^ 2 < 182 * 5.0e-10 ∧ (182 * 5.0e-10 : ℝ) < (0.31e-3 : ℝ) ^ 2 := by norm_num

theorem kick : (61e-6 : ℝ) < 180 * 1e-6 / (2 * 1.47) ∧ (180 * 1e-6 / (2 * 1.47) : ℝ) < (62e-6 : ℝ) := by norm_num

/-- luminosity in cm⁻² s⁻¹ with σ = 16.7 µm = 1.67e-3 cm -/
def lumi : ℝ := 11245 * 2808 * (1.15e11) ^ 2 / (4 * Real.pi * (1.67e-3) ^ 2)

theorem lumi_value : (1.1e34 : ℝ) < lumi ∧ lumi < (1.2e34 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold lumi
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## LEP and the tides -/

/-- 0.6 mm in 26.7 km changes the energy by about 1.2e-4 -/
theorem tide_example : (1.2e-4 : ℝ) < 6e-4 / 26700 / 1.86e-4 ∧ (6e-4 / 26700 / 1.86e-4 : ℝ) < (1.22e-4 : ℝ) := by
  constructor <;> norm_num

/-- tidal coefficient, ppm per µgal -/
axiom kappa : ℝ
axiom kappa_bar : (pm (-0.86) 0.08).mem kappa

theorem tide_within_error_bar : (pm (-0.86) 0.08).mem (-0.9 : ℝ) := by
  constructor <;> norm_num [pm]

/-- the effect is real: zero lies outside the bar -/
theorem no_tide_outside_error_bar : kappa < 0 := by
  have h : kappa ≤ (-0.86 + 0.08 : ℝ) := kappa_bar.2
  linarith [show (-0.86 + 0.08 : ℝ) < 0 by norm_num]

end

end WikiPhysics.AcceleratorPhysics
