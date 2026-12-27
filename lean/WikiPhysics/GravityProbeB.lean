import Mathlib

/-!
# Gravity Probe B

What is checked (worked examples of the article; orbit radius `r = 7027 km`):
* `orbital_speed`: `v = √(GM/r)` lies between 7531 and 7532 m/s.
* `orbital_period`: `2πr/v` lies between 5859 s and 5866 s (about 97.7 minutes).
* `geodetic_formula`: `(3/2)·GM·v/(c² r²)` with `v² = GM/r` equals `(3/2)·(GM)^{3/2}/(c² r^{5/2})`
  in the squared form `Ω² = (9/4)·(GM)³/(c⁴ r⁵)`.
* `geodetic_theory`: the de Sitter rate converted to mas/yr lies between 6600 and 6610.
* `frame_dragging_polar`: `3·(1/2) − 1 = 1/2`, the orbit average of the Schiff term `3(J·r̂)r̂ − J`.
* `frame_dragging_theory`: `G I ω/(2c²r³)` in mas/yr lies between 40.7 and 40.9, and the
  projected drift (times `cos δ = 0.957` for IM Pegasi) lies between 38.9 and 39.2.
* `ppn_split`: `γ + 1/2 = 3/2` for `γ = 1`.
* `london_field`: `2 mₑ ω / e` for an 80 Hz rotor lies between 5.7 nT and 5.75 nT.
* `geodetic_within_error_bar`, `frame_dragging_within_error_bar`: GR agrees with the measured
  drifts; `geodetic_excludes_newton`, `frame_dragging_excludes_zero`: the measurements exclude
  zero precession.
* `gamma_bound`: the measured geodetic rate gives `|γ − 1| < 0.02` (with our combined bar).

**Experimental axioms (published bars).** Everitt et al., Phys. Rev. Lett. 106, 221101 (2011):
geodetic drift 6601.8 ± 18.3 mas/yr and frame-dragging drift 37.2 ± 7.2 mas/yr (1σ). The axioms
use exactly these ±1σ intervals. The theorems compare with our theory window, so the agreement
statements use a combined tolerance chosen by us.

Inputs (not derived): GM of the Earth, Earth's moment of inertia 8.034e37 kg m² and rotation rate,
the orbit radius 7027 km, `cos δ = 0.957` for the guide star (declination about +16.8°, from
memory), and the 80 Hz rotor frequency used for illustration.
Not checked: the derivation of the de Sitter and Schiff formulas from general relativity, the
oblateness (J2) correction, the data analysis and the figure.
-/

namespace WikiPhysics.GravityProbeB

noncomputable section

def GM : ℝ := 3.986004418e14
def c : ℝ := 299792458
def r : ℝ := 7.027e6
/-- Julian year in s. -/
def yr : ℝ := 3.15576e7
/-- Orbital speed. -/
def v : ℝ := Real.sqrt (GM / r)

theorem orbital_speed : (7531 : ℝ) < v ∧ v < 7532 := by
  unfold v GM r
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem orbital_period : (5859 : ℝ) < 2 * Real.pi * r / v ∧ 2 * Real.pi * r / v < 5866 := by
  have h := orbital_speed
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hv : (0 : ℝ) < v := by linarith [h.1]
  unfold r
  constructor
  · rw [lt_div_iff₀ hv]; nlinarith [h.2, h1]
  · rw [div_lt_iff₀ hv]; nlinarith [h.1, h2]

theorem geodetic_formula (G M c r v : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) (hv : v ^ 2 = G * M / r) :
    ((3 / 2) * G * M * v / (c ^ 2 * r ^ 2)) ^ 2 = (9 / 4) * (G * M) ^ 3 / (c ^ 4 * r ^ 5) := by
  have : ((3 / 2) * G * M * v / (c ^ 2 * r ^ 2)) ^ 2
      = (9 / 4) * (G * M) ^ 2 * v ^ 2 / (c ^ 4 * r ^ 4) := by
    first | (field_simp; ring) | field_simp
  rw [this, hv]
  first | (field_simp; ring) | field_simp

/-- de Sitter rate in mas/yr: `(3/2) GM v/(c² r²) · yr · 648000000/π`. -/
def geo : ℝ := (3 / 2) * GM * v / (c ^ 2 * r ^ 2) * yr * 648000000 / Real.pi

theorem geodetic_theory : (6600 : ℝ) < geo ∧ geo < 6610 := by
  have h := orbital_speed
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  unfold geo GM c r yr
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith [h.1, h2]
  · rw [div_lt_iff₀ hp]; nlinarith [h.2, h1]

theorem frame_dragging_polar : (3 : ℝ) * (1 / 2) - 1 = 1 / 2 := by norm_num

def G : ℝ := 6.6743e-11
def I : ℝ := 8.034e37
def ω : ℝ := 7.2921e-5

/-- Orbit-averaged Lense–Thirring (Schiff) rate in mas/yr, polar orbit. -/
def fd : ℝ := G * I * ω / (2 * c ^ 2 * r ^ 3) * yr * 648000000 / Real.pi

theorem frame_dragging_theory :
    (40.7 : ℝ) < fd ∧ fd < 40.9 ∧ (38.9 : ℝ) < fd * 0.957 ∧ fd * 0.957 < 39.2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have a : (40.7 : ℝ) < fd := by
    unfold fd G I ω c r yr; rw [lt_div_iff₀ hp]; nlinarith [h2]
  have b : fd < 40.9 := by
    unfold fd G I ω c r yr; rw [div_lt_iff₀ hp]; nlinarith [h1]
  refine ⟨a, b, by linarith, by linarith⟩

theorem ppn_split : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num

theorem london_field :
    (5.7e-9 : ℝ) < 2 * 9.1093837e-31 * (2 * Real.pi * 80) / 1.602176634e-19 ∧
      2 * 9.1093837e-31 * (2 * Real.pi * 80) / 1.602176634e-19 < 5.75e-9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Measured geodetic drift (magnitude, mas/yr), PRL 2011: 6601.8 ± 18.3. -/
axiom geo_meas : ℝ
axiom geo_measured : (6583.5 : ℝ) < geo_meas ∧ geo_meas < 6620.1

/-- Measured frame-dragging drift (magnitude, mas/yr), PRL 2011: 37.2 ± 7.2. -/
axiom fd_meas : ℝ
axiom fd_measured : (30.0 : ℝ) < fd_meas ∧ fd_meas < 44.4

theorem geodetic_within_error_bar : |geo - geo_meas| < 30 := by
  have h := geodetic_theory
  have m := geo_measured
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, m.1, m.2]

theorem frame_dragging_within_error_bar : |fd * 0.957 - fd_meas| < 10 := by
  have h := frame_dragging_theory
  have m := fd_measured
  rw [abs_lt]; constructor <;> linarith [h.2.2.1, h.2.2.2, m.1, m.2]

/-- Newtonian gravity predicts no precession; the measured drift is far from zero. -/
theorem geodetic_excludes_newton : (6500 : ℝ) < geo_meas := by linarith [geo_measured.1]

theorem frame_dragging_excludes_zero : (4 : ℝ) * 7.2 < fd_meas := by
  linarith [fd_measured.1]

/-- With `Ω ∝ (γ + 1/2)`, `γ = (3/2)·(measured/predicted) − 1/2`; our window gives `|γ − 1| < 0.02`. -/
theorem gamma_bound :
    |((3 / 2) * (geo_meas / geo) - 1 / 2) - 1| < 0.02 := by
  have h := geodetic_theory
  have m := geo_measured
  have hg : (0 : ℝ) < geo := by linarith [h.1]
  have hg' : geo ≠ 0 := ne_of_gt hg
  have e : ((3 / 2) * (geo_meas / geo) - 1 / 2) - 1 = (3 / 2) * (geo_meas - geo) / geo := by
    first | (field_simp; ring) | field_simp
  rw [e, abs_lt]
  constructor
  · rw [lt_div_iff₀ hg]; nlinarith [h.1, h.2, m.1, m.2]
  · rw [div_lt_iff₀ hg]; nlinarith [h.1, h.2, m.1, m.2]

end

end WikiPhysics.GravityProbeB
