import WikiPhysics.Basic
import WikiPhysics.GravitationalRedshift

/-!
# Pound–Rebka experiment — ניסוי פאונד–רבקה

**Experimental axioms (published bars).**
* `up`, `down`: shifts of the first runs with the source at the bottom and at the top, −19.7 ± 0.8 and
  −15.5 ± 0.8 (units of 10⁻¹⁵);
* `net10`: the ten-day result, 2.56 ± 0.25 (units of 10⁻¹⁵);
* the Pound–Snider ratio 0.9990 ± 0.0076 is taken from the module `GravitationalRedshift`.

**Theory.** `z = g h/c²` in units of 10⁻¹⁵ with g = 9.81 m/s², h = 22.5 m.
* `net_within_error_bar`: z lies inside the ten-day bar; `no_shift_excluded`: zero does not;
* `first_runs`: half the up/down difference lies in [1.3, 2.9] for all values in the two bars, which contains z;
* `offset_removed`: the constant instrumental offset cancels in the difference.

Derivation checks: `lift_shift`, `energy_cycle`, `slope_at_inflection` (the slope of the Lorentz line at w/√3, written
with v² = w²/3), and the numbers for the natural width, recoil energy, equivalent speed, count asymmetry, number of photons
and the temperature shift per kelvin (classical limit).

**Not checked:** the Mössbauer effect itself and the analysis of the systematic errors.
-/

namespace WikiPhysics.PoundRebka

noncomputable section

axiom up : ℝ
axiom up_bar : (pm (-19.7) 0.8).mem up
axiom down : ℝ
axiom down_bar : (pm (-15.5) 0.8).mem down
axiom net10 : ℝ
axiom net10_bar : (pm 2.56 0.25).mem net10

/-- Predicted fractional shift in units of 10⁻¹⁵. -/
def z : ℝ := 9.81 * 22.5 / 299792458 ^ 2 * 1e15

theorem z_value : 2.45 < z ∧ z < 2.46 := by unfold z; constructor <;> norm_num

theorem net_within_error_bar : (pm 2.56 0.25).mem z := by
  obtain ⟨a, b⟩ := z_value
  constructor
  · show (2.56 : ℝ) - 0.25 ≤ z
    linarith
  · show z ≤ (2.56 : ℝ) + 0.25
    linarith

theorem no_shift_excluded : 0 < net10 := by
  obtain ⟨a, b⟩ := net10_bar
  linarith

theorem first_runs : 1.3 ≤ (down - up) / 2 ∧ (down - up) / 2 ≤ 2.9 ∧ 1.3 < z ∧ z < 2.9 := by
  obtain ⟨a, b⟩ := up_bar
  obtain ⟨c, d⟩ := down_bar
  obtain ⟨e, f⟩ := z_value
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem offset_removed (d0 s : ℝ) : ((d0 + s) - (d0 - s)) / 2 = s ∧ ((d0 + s) + (d0 - s)) / 2 = d0 := by
  constructor <;> ring

theorem snider_within_error_bar : |GravitationalRedshift.pound_snider_ratio - 1| < 0.009 := by
  obtain ⟨a, b⟩ := GravitationalRedshift.pound_snider_measured
  rw [abs_lt]
  constructor <;> linarith

/-! ## Derivations -/

theorem lift_shift (g h c : ℝ) : g * (h / c) / c = g * h / c ^ 2 := by ring

/-- Gain of the closed cycle without a redshift: `(m + E/c²)gh − mgh = E g h/c²`. -/
theorem energy_cycle (m E g h c : ℝ) : (m + E / c ^ 2) * g * h - m * g * h = E * (g * h / c ^ 2) := by ring

/-- Slope of `f/(1 + (v/w)²)`, i.e. `2 f v w²/(w² + v²)²`, squared, at `v² = w²/3`: `(27/64) f²/w²`. -/
theorem slope_at_inflection (f v w : ℝ) (hw : w ≠ 0) (h : v ^ 2 = w ^ 2 / 3) :
    (2 * f * v * w ^ 2 / (w ^ 2 + v ^ 2) ^ 2) ^ 2 = 27 / 64 * (f ^ 2 / w ^ 2) := by
  have e : (2 * f * v * w ^ 2 / (w ^ 2 + v ^ 2) ^ 2) ^ 2
      = 4 * f ^ 2 * v ^ 2 * w ^ 4 / (w ^ 2 + v ^ 2) ^ 4 := by rw [div_pow]; ring
  rw [e, h]
  have e2 : (w ^ 2 + w ^ 2 / 3) ^ 4 = 256 / 81 * w ^ 8 := by ring
  rw [e2]
  first | (field_simp; ring) | field_simp

/-! ## Numbers -/

theorem natural_width :
    3.2e-13 < 6.582e-16 * 0.6931 / 9.8e-8 / (14413 : ℝ) ∧ 6.582e-16 * 0.6931 / 9.8e-8 / (14413 : ℝ) < 3.3e-13 := by
  constructor <;> norm_num

theorem recoil :
    1.95e-3 < (14413 : ℝ) ^ 2 / (2 * 56.9 * 9.315e8) ∧ (14413 : ℝ) ^ 2 / (2 * 56.9 * 9.315e8) < 1.97e-3 := by
  constructor <;> norm_num

theorem equivalent_speed :
    7.3e-7 < (9.81 : ℝ) * 22.5 / 299792458 ∧ (9.81 : ℝ) * 22.5 / 299792458 < 7.4e-7 := by
  constructor <;> norm_num

theorem count_asymmetry :
    1.0e-3 < 0.65 * 0.3 * 7.36e-4 / 0.17 / (1 - 3 / 4 * 0.3 : ℝ) ∧
    0.65 * 0.3 * 7.36e-4 / 0.17 / (1 - 3 / 4 * 0.3 : ℝ) < 1.1e-3 := by
  constructor <;> norm_num

theorem photons_needed : 8.0e7 < 1 / (1.1e-4 : ℝ) ^ 2 ∧ 1 / (1.1e-4 : ℝ) ^ 2 < 8.5e7 := by
  constructor <;> norm_num

theorem temperature_shift :
    2.4e-15 < 1.5 * 8.617e-5 / (56.9 * 9.315e8 : ℝ) ∧ 1.5 * 8.617e-5 / (56.9 * 9.315e8 : ℝ) < 2.5e-15 := by
  constructor <;> norm_num

theorem optical_clock : 1.0e-18 < (9.81 : ℝ) * 0.01 / 299792458 ^ 2 ∧ (9.81 : ℝ) * 0.01 / 299792458 ^ 2 < 1.1e-18 := by
  constructor <;> norm_num

end

end WikiPhysics.PoundRebka
