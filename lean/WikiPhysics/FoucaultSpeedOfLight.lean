import WikiPhysics.Basic

/-!
# Foucault's measurements of the speed of light

Checks for the Hebrew article "המדידות של פוקו של מהירות האור":

* reflection doubles angles: turning a mirror by `θ` turns the reflected ray by `2θ`;
* the rotating-mirror formula: with the mirror turning at `ω`, distance `h` to the fixed mirror,
  and slit at distance `r` from the rotating mirror, the image moves by `s = 2θ r` with
  `θ = 2hω/c`, so `c = 4 h ω r / s`;
* Michelson 1879 (h = 605.4 m, 257 rev/s, r = 10 m): an image shift of 13.0–13.1 cm;
* Foucault 1850: in a 4 m arm with 3 m of water, the wave theory predicts a shift 1.25 times
  that of the air arm and the emission theory 0.81 times; the two predictions for the water
  speed differ by a factor `n²`;
* the historical values as axioms with error bars: 1862 (298 000 ± 500 km/s) and 1879
  (299 944 ± 51 km/s) are outside their error bars, 1926 (299 796 ± 4 km/s) is within;
  the 1862 value is 0.59–0.60 % low and the 1879 value 0.05 % high.
-/

namespace WikiPhysics.FoucaultSpeedOfLight

open WikiPhysics

/-- In two dimensions a ray at angle `α` reflected by a mirror whose normal is at angle `β`
leaves at angle `2β - α + π`; turning the mirror by `θ` adds `2θ`. -/
theorem reflection_doubles (α β θ : ℝ) :
    (2 * (β + θ) - α + Real.pi) - (2 * β - α + Real.pi) = 2 * θ := by
  ring

/-- Solving `s = 2 r (2 h ω / c)` for `c`. -/
theorem solve_c (s r h ω c : ℝ) (hs : s ≠ 0) (hc : c ≠ 0) (h1 : s = 2 * r * (2 * h * ω / c)) :
    c = 4 * h * ω * r / s := by
  rw [eq_div_iff hs, h1]
  field_simp <;> ring

/-- Michelson 1879: shift `4 h (2π f) r / c` with `h = 605.4 m`, `f = 257 s⁻¹`, `r = 10 m`. -/
theorem michelson_shift :
    0.130 < 4 * 605.4 * (2 * Real.pi * 257) * 10 / c ∧
      4 * 605.4 * (2 * Real.pi * 257) * 10 / c < 0.131 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hc : (0 : ℝ) < c := by norm_num [c]
  constructor
  · rw [lt_div_iff₀ hc]; norm_num [c]; nlinarith
  · rw [div_lt_iff₀ hc]; norm_num [c]; nlinarith

/-- Arago's test, 4 m arm with 3 m of water (`n = 1.333`): the image shift is proportional to
the travel time. -/
theorem arago_ratios :
    ((4 - 3) + 1.333 * 3) / (4 : ℝ) = 1.24975 ∧
      0.81 < ((4 - 3) + 3 / 1.333) / (4 : ℝ) ∧ ((4 - 3) + 3 / 1.333) / (4 : ℝ) < 0.82 := by
  norm_num

/-- The emission theory (tangential velocity conserved) predicts `v_water = n v_air`, the wave
theory `v_water = v_air / n`; their ratio is `n²` (16/9 for `n = 4/3`). -/
theorem emission_vs_wave (n v : ℝ) (hn : n ≠ 0) (hv : v ≠ 0) : (n * v) / (v / n) = n ^ 2 := by
  field_simp <;> ring

/-! ## Historical values as measurements -/

/-- Foucault 1862, in km/s. -/
axiom c_1862 : ℝ
axiom c_1862_bar : (pm 298000 500).mem c_1862

/-- Michelson 1879, in km/s. -/
axiom c_1879 : ℝ
axiom c_1879_bar : (pm 299944 51).mem c_1879

/-- Michelson 1926, in km/s. -/
axiom c_1926 : ℝ
axiom c_1926_bar : (pm 299796 4).mem c_1926

/-- The exact value (km/s) lies inside Michelson's 1926 error bar. -/
theorem michelson1926_within_error_bar : (pm 299796 4).mem (c / 1000) := by
  norm_num [c, pm, Bar.mem]

/-- … but outside Foucault's 1862 and Michelson's 1879 bars. -/
theorem foucault1862_outside_error_bar : ¬ (pm 298000 500).mem (c / 1000) := by
  norm_num [c, pm, Bar.mem]

theorem michelson1879_outside_error_bar : ¬ (pm 299944 51).mem (c / 1000) := by
  norm_num [c, pm, Bar.mem]

/-- Relative errors of the central values. -/
theorem relative_errors :
    0.0059 < (c / 1000 - 298000) / (c / 1000) ∧ (c / 1000 - 298000) / (c / 1000) < 0.0060 ∧
      0.00050 < (299944 - c / 1000) / (c / 1000) ∧ (299944 - c / 1000) / (c / 1000) < 0.00051 := by
  norm_num [c]

/-- Whatever the true 1926 reading, it differs from the exact value by less than 8 km/s. -/
theorem c1926_close : |c_1926 - c / 1000| < 8 := by
  obtain ⟨h1, h2⟩ := c_1926_bar
  simp only at h1 h2
  rw [abs_lt]
  simp only [c]
  constructor <;> linarith

end WikiPhysics.FoucaultSpeedOfLight
