import WikiPhysics.Basic

/-!
# Ionosonde (יונוסונדה)

**No experimental axiom.** The article explains how the delay of a radio echo is turned into a
height and a density; the layer parameters in the examples are typical round numbers chosen for the
example. The constant `f² = 80.6 N` (SI) is an input here; it is derived from measured constants
in `AppletonHartree.lean`.

What is checked:
* `linear_layer`: `−2Z√(1 − z/Z)` is an antiderivative of the group index `1/√(1 − z/Z)` of a linear
  layer, and its increment over the layer is `2Z`: the virtual depth is twice the true one;
* `parabolic_primitive`: `log(u + √(u² − b))` is an antiderivative of `1/√(u² − b)`, the integral for a
  parabolic layer;
* `parabolic_example`: at 0.6 of the critical frequency with half-thickness 100 km the virtual depth
  `100·0.3·log 4` lies between 41.5 and 41.6 km, the true depth is 20 km;
* `abel_check`: `(2/π)∫₀^{π/2} 2 sin² θ dθ = 1`: the inversion formula recovers the true depth of the
  linear layer;
* `density_example`: 8 MHz corresponds to a density between 7.9e11 and 8.0e11 per cubic metre;
* `delay_example`, `pulse_example`, `chirp_example`: 300 km is 2.0 ms, a 100 μs pulse is 15 km, and a sweep of
  100 kHz/s turns 2 ms into 200 Hz;
* `x_mode`: the X-wave cutoff `f² − f f_H − f₀² = 0` for 8 and 1.2 MHz has its root between 8.62 and
  8.63 MHz.

Not checked: ray optics near the reflection point, the influence of the magnetic field on the group
delay, and the figure.
-/

namespace WikiPhysics.Ionosonde

open WikiPhysics

theorem linear_layer (Z z : ℝ) (hZ : 0 < Z) (hz : z < Z) :
    HasDerivAt (fun t : ℝ => -2 * Z * Real.sqrt (1 - t / Z)) (1 / Real.sqrt (1 - z / Z)) z ∧
    -2 * Z * Real.sqrt (1 - Z / Z) - -2 * Z * Real.sqrt (1 - 0 / Z) = 2 * Z := by
  have hp : 0 < 1 - z / Z := by
    have : z / Z < 1 := (div_lt_one hZ).mpr hz
    linarith
  constructor
  · have h1 : HasDerivAt (fun t : ℝ => 1 - t / Z) (-(1 / Z)) z := by
      have := ((hasDerivAt_id' z).div_const Z).const_sub 1
      simpa using this
    have h2 := (h1.sqrt hp.ne').const_mul (-2 * Z)
    convert h2 using 1
    have hs : Real.sqrt (1 - z / Z) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    set s := Real.sqrt (1 - z / Z) with hsd
    have hZ' : Z ≠ 0 := hZ.ne'
    field_simp
  · rw [div_self hZ.ne']; simp

theorem parabolic_primitive (b u : ℝ) (hu : 0 < u) (hb : 0 < u ^ 2 - b) :
    HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 - b))) (1 / Real.sqrt (u ^ 2 - b)) u := by
  have hs : 0 < Real.sqrt (u ^ 2 - b) := Real.sqrt_pos.mpr hb
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - b) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).sub_const b
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - b)) (2 * u / (2 * Real.sqrt (u ^ 2 - b))) u :=
    h1.sqrt hb.ne'
  have h3 : HasDerivAt (fun t : ℝ => t + Real.sqrt (t ^ 2 - b))
      (1 + 2 * u / (2 * Real.sqrt (u ^ 2 - b))) u := (hasDerivAt_id' u).add h2
  have h4 := h3.log (by positivity : u + Real.sqrt (u ^ 2 - b) ≠ 0)
  convert h4 using 1
  set s := Real.sqrt (u ^ 2 - b) with hsd
  have h5 : 1 + 2 * u / (2 * s) = (u + s) / s := by
    rw [mul_div_mul_left _ _ two_ne_zero, eq_div_iff hs.ne', add_mul, div_mul_cancel₀ _ hs.ne']
    ring
  have h6 : u + s ≠ 0 := by positivity
  rw [h5, div_div, mul_comm s, ← div_div, div_self h6]

theorem parabolic_example :
    (41.5 : ℝ) < 100 * 0.6 / 2 * Real.log ((1 + 0.6) / (1 - 0.6)) ∧
    100 * 0.6 / 2 * Real.log ((1 + 0.6) / (1 - 0.6)) < (41.6 : ℝ) ∧
    100 * (1 - Real.sqrt (1 - 0.6 ^ 2)) = (20 : ℝ) := by
  have e : ((1 + 0.6) / (1 - 0.6) : ℝ) = 2 ^ 2 := by norm_num
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [e, Real.log_pow]
  have s : Real.sqrt (1 - 0.6 ^ 2) = 0.8 := by
    rw [show (1 - 0.6 ^ 2 : ℝ) = 0.8 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · rw [s]; norm_num

theorem abel_check : 2 / Real.pi * ∫ t in (0 : ℝ)..(Real.pi / 2), 2 * Real.sin t ^ 2 = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  have := Real.pi_ne_zero
  simp
  field_simp

theorem density_example : (7.9e11 : ℝ) < (8e6) ^ 2 / 80.6 ∧ (8e6) ^ 2 / 80.6 < (8.0e11 : ℝ) := by
  constructor <;> norm_num

theorem delay_example : (2.0e-3 : ℝ) < 2 * 300000 / c ∧ 2 * 300000 / c < (2.002e-3 : ℝ) := by
  unfold c; constructor <;> norm_num

theorem pulse_example : (14900 : ℝ) < c * 1e-4 / 2 ∧ c * 1e-4 / 2 < (15000 : ℝ) := by
  unfold c; constructor <;> norm_num

theorem chirp_example : (100000 * 0.002 : ℝ) = 200 := by norm_num

theorem x_mode : (8.62 : ℝ) ^ 2 - 8.62 * 1.2 - 8 ^ 2 < 0 ∧ (0 : ℝ) < (8.63 : ℝ) ^ 2 - 8.63 * 1.2 - 8 ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.Ionosonde
