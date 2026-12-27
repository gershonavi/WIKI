import WikiPhysics.Basic

/-!
# Sound intensity (עוצמת קול)

**No experimental axiom.** The article derives the intensity from the linear acoustic equations and
illustrates it with numbers for air (`ρc ≈ 413 Pa·s/m` at 20 °C, a tabulated input quoted from
memory); it does not compare a prediction with one published measurement.

What is checked:
* `progressive_average`: `∫₀^{2π} cos t (cos t + a sin t) dt = π` for every `a`: in a spherical wave
  the out-of-phase part `a = 1/(kr)` of the velocity carries no mean power;
* `standing_average`: `∫₀^{2π} sin t cos t dt = 0`: no mean power in a pure standing wave;
* `partial_reflection`: `(A + B)(A − B) = A² − B²`, and a reflection factor 0.9 leaves 19 %;
* `one_pascal`: 1 Pa corresponds to an intensity between 2.42e-3 and 2.43e-3 W/m², and `threshold`:
  20 μPa to between 0.968e-12 and 0.969e-12 W/m²;
* `displacement_threshold`: the amplitude at 1 kHz at the threshold is between 1.08e-11 and
  1.10e-11 m (with `√2·p/(ρc·2πf)`, checked through its square);
* `orchestra`: 1 W at 10 m is above 89.0 and below 89.5 dB (in the form of integer powers of the
  ratio, so that no logarithm is needed);
* `double_source`: `10^59 < 2^196` and `2^93 < 10^28`, that is `590/196 < 10 log₁₀ 2 < 280/93`, so
  `10 log₁₀ 2` lies between 3.010 and 3.011;
* `inverse_square`: doubling the distance divides the intensity by 4;
* `probe_estimate`: the two-microphone estimate for a plane wave: `sin(a+b) − sin(a−b)`-type identity
  behind the factor `sin(kΔ)/(kΔ)`;
* `mismatch_example`: 0.3 degrees against `kΔ` at 63 Hz and 12 mm is an error between 37 and 39 %.

Not checked: the differential energy theorem itself and the figure.
-/

namespace WikiPhysics.SoundIntensity

open Real

theorem progressive_average (a : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), cos t * (cos t + a * sin t) = π := by
  have e : (fun t : ℝ => cos t * (cos t + a * sin t)) =
      fun t => cos t ^ 2 + a * (sin t * cos t) := by funext t; ring
  rw [e, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ => cos t ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => a * (sin t * cos t)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_mul_cos₁]
  simp

theorem standing_average : ∫ t in (0 : ℝ)..(2 * π), sin t * cos t = 0 := by
  rw [integral_sin_mul_cos₁]; simp

theorem partial_reflection (A B : ℝ) : (A + B) * (A - B) = A ^ 2 - B ^ 2 ∧
    (1 - 0.9 ^ 2 : ℝ) = 0.19 := by
  constructor
  · ring
  · norm_num

theorem one_pascal : (2.42e-3 : ℝ) < 1 ^ 2 / 413 ∧ 1 ^ 2 / 413 < (2.43e-3 : ℝ) := by
  constructor <;> norm_num

theorem threshold : (0.968e-12 : ℝ) < (20e-6) ^ 2 / 413 ∧ (20e-6) ^ 2 / 413 < (0.969e-12 : ℝ) := by
  constructor <;> norm_num

/-- square of the displacement amplitude: `2 (p/(ρ c ω))²` with `ω = 2π·1000`. -/
theorem displacement_threshold :
    (1.08e-11 : ℝ) ^ 2 < 2 * (20e-6 / (413 * (2 * π * 1000))) ^ 2 ∧
    2 * (20e-6 / (413 * (2 * π * 1000))) ^ 2 < (1.10e-11 : ℝ) ^ 2 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have hp : (0 : ℝ) < 413 * (2 * π * 1000) := by positivity
  have l : (7.70e-12 : ℝ) < 20e-6 / (413 * (2 * π * 1000)) := by
    rw [lt_div_iff₀ hp]; nlinarith
  have u : 20e-6 / (413 * (2 * π * 1000)) < (7.71e-12 : ℝ) := by
    rw [div_lt_iff₀ hp]; nlinarith
  have l2 := pow_lt_pow_left₀ l (by norm_num) (n := 2) (by norm_num)
  have u2 := pow_lt_pow_left₀ u (by positivity) (n := 2) (by norm_num)
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left l2 (by norm_num : (0 : ℝ) < 2)); norm_num
  · refine lt_trans (mul_lt_mul_of_pos_left u2 (by norm_num : (0 : ℝ) < 2)) ?_; norm_num

/-- `I/I₀ = 10¹²/(4π·10²)`; its 10th power exceeds `10^89`, its 20th is below `10^179`. -/
theorem orchestra : (7.95e8 : ℝ) < 1e12 / (4 * π * 10 ^ 2) ∧ 1e12 / (4 * π * 10 ^ 2) < (7.96e8 : ℝ) ∧
    (10 : ℝ) ^ 89 < (7.95e8) ^ 10 ∧ (7.96e8 : ℝ) ^ 20 < 10 ^ 179 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have hp : (0 : ℝ) < 4 * π * 10 ^ 2 := by positivity
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem double_source : (10 : ℕ) ^ 59 < 2 ^ 196 ∧ (2 : ℕ) ^ 93 < 10 ^ 28 ∧
    (3.010 : ℝ) < 590 / 196 ∧ (280 / 93 : ℝ) < 3.011 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem inverse_square (P r : ℝ) (hr : r ≠ 0) :
    P / (4 * π * (2 * r) ^ 2) = P / (4 * π * r ^ 2) / 4 := by
  have := pi_ne_zero
  field_simp
  norm_num

/-- The mean of the two pressures is `cos(θ) cos(δ)`, their difference `2 sin θ sin δ`; with
`2 sin δ cos δ = sin 2δ` and `2δ = kΔ` the estimate is `sin(kΔ)/(kΔ)`. -/
theorem probe_estimate (θ δ : ℝ) :
    (cos (θ + δ) + cos (θ - δ)) / 2 = cos θ * cos δ ∧
    cos (θ - δ) - cos (θ + δ) = 2 * (sin θ * sin δ) ∧
    2 * (sin δ * cos δ) = sin (2 * δ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cos_add, cos_sub]; ring
  · rw [cos_add, cos_sub]; ring
  · rw [sin_two_mul]; ring

theorem mismatch_example : (0.37 : ℝ) < (0.3 * π / 180) / (2 * π * 63 / 343 * 0.012) ∧
    (0.3 * π / 180) / (2 * π * 63 / 343 * 0.012) < (0.39 : ℝ) := by
  have h : (0.3 * π / 180) / (2 * π * 63 / 343 * 0.012) = 0.3 / 180 / (2 * 63 / 343 * 0.012) := by
    have := pi_ne_zero
    field_simp
  rw [h]; constructor <;> norm_num

end WikiPhysics.SoundIntensity
