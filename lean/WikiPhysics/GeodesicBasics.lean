import WikiPhysics.Basic

/-!
# Geodesic — גאודזה

* `length_energy`: (Σ/average form) (a + b)² ≤ 2 (a² + b²), the two-step version of L² ≤ 2 E Δt; `can`, `cube`.
* `flight_cos`: cos θ = 3/4 for two points at latitude 60° and 90° of longitude apart; `flight_shorter`: the geodesic is shorter than the parallel.
* `line_polar`: the line x = 1, y = t satisfies r̈ = r φ̇² and r² φ̇ = 1.
* `jacobi_sin`, `jacobi_sinh`: y'' = −y and y'' = y.
* `hyperbolic_example`, `hyperbolic_log`.
* `deflection_primitive`: d/dx [x/(b √(x²+b²))]; stated for the square root as a function s with s² = x² + b².
* `deflection`: 4 G M/(c² b) at the solar limb lies between 1.750 and 1.752 seconds of arc.

**Experimental axiom.** Principe 1919: 1.61 ± 0.30 seconds of arc (published probable error). `principe_within_error_bar`.
`sobral`: 1.75 is outside 1.98 ± 0.12 (probable error) and inside two standard deviations, 1.98 ± 0.36; `newton_excluded`: 0.875 is outside that.
GM of the Sun and its radius 6.957e8 m are used as given (from memory).

**Not proved here:** the general geodesic equation and the Jacobi equation on a general surface.
-/

namespace WikiPhysics.GeodesicBasics

noncomputable section

/-- seconds of arc -/
axiom principe : ℝ
axiom principe_bar : (pm 1.61 0.30).mem principe

theorem length_energy (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]

theorem can : (15.6 : ℝ) ^ 2 < 12 ^ 2 + 10 ^ 2 ∧ (12 : ℝ) ^ 2 + 10 ^ 2 < 15.7 ^ 2 := by norm_num

theorem cube : (2 : ℝ) ^ 2 + 1 ^ 2 < 2.414 ^ 2 := by norm_num

/-- sin 60° = s with s² = 3/4, cos 60° = 1/2, cos 90° = 0 -/
theorem flight_cos (s : ℝ) (h : s ^ 2 = 3 / 4) : s * s + 1 / 2 * (1 / 2) * 0 = 3 / 4 := by linarith [h, sq s]

/-- the angle of the geodesic is below π/4, the parallel has length π/4 · R -/
theorem flight_shorter : Real.arccos (3 / 4) < Real.pi / 4 := by
  have h1 : Real.cos (Real.pi / 4) < 3 / 4 := by
    rw [Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 < 1.5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h3 : Real.arccos (3 / 4) < Real.arccos (Real.cos (Real.pi / 4)) := by
    apply Real.arccos_lt_arccos
    · linarith [Real.neg_one_le_cos (Real.pi / 4)]
    · exact h1
    · norm_num
  rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h3

/-- r² = 1 + t², φ̇ = 1/(1+t²), r r̈ + ṙ² = 1 with r ṙ = t -/
theorem line_polar (r t rd rdd : ℝ) (hr : r ≠ 0) (h : r ^ 2 = 1 + t ^ 2) (h1 : r * rd = t) (h2 : r * rdd + rd ^ 2 = 1) :
    r ^ 3 * rdd = 1 ∧ r ^ 2 * (1 / r ^ 2) = 1 := by
  constructor
  · have : r ^ 2 * (r * rdd) = r ^ 2 - (r * rd) ^ 2 := by linear_combination r ^ 2 * h2
    rw [h1] at this
    linear_combination this + h
  · field_simp

theorem jacobi_sin (s : ℝ) : HasDerivAt Real.sin (Real.cos s) s ∧ HasDerivAt Real.cos (-Real.sin s) s :=
  ⟨Real.hasDerivAt_sin s, Real.hasDerivAt_cos s⟩

theorem jacobi_sinh (s : ℝ) : HasDerivAt Real.sinh (Real.cosh s) s ∧ HasDerivAt Real.cosh (Real.sinh s) s :=
  ⟨Real.hasDerivAt_sinh s, Real.hasDerivAt_cosh s⟩

theorem hyperbolic_example : (1 : ℝ) + (6 - 0) ^ 2 / (2 * 4 * 4) = 2.125 ∧ (2.125 : ℝ) ^ 2 - 1 = 1.875 ^ 2 ∧ (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by norm_num

theorem hyperbolic_log : Real.cosh (Real.log 4) = 2.125 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem hyperbolic_shorter : Real.log 4 < 1.5 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]
  have := Real.log_two_lt_d9
  linarith

/-- the derivative of x/(b s) is (s − x·x/s)/(b s²) = b/s³ -/
theorem deflection_primitive (x b s : ℝ) (hb : b ≠ 0) (hs : s ≠ 0) (h : s ^ 2 = x ^ 2 + b ^ 2) :
    (s - x * (x / s)) / (b * s ^ 2) = b / s ^ 3 := by
  have h1 : s - x * (x / s) = b ^ 2 / s := by
    field_simp
    linarith
  rw [h1]
  field_simp

/-- 4 G M/(c² b) in seconds of arc -/
def deflectionSun : ℝ := 4 * 1.32712440018e20 / (c ^ 2 * 6.957e8) * (180 * 3600 / Real.pi)

theorem deflection : (1.750 : ℝ) < deflectionSun ∧ deflectionSun < 1.752 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have e : deflectionSun = (4 * 1.32712440018e20 / (299792458 ^ 2 * 6.957e8) * (180 * 3600)) / Real.pi := by
    unfold deflectionSun c; ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ p0]
    have : (1.750 : ℝ) * 3.1416 < 4 * 1.32712440018e20 / (299792458 ^ 2 * 6.957e8) * (180 * 3600) := by norm_num
    linarith
  · rw [div_lt_iff₀ p0]
    have : (4 : ℝ) * 1.32712440018e20 / (299792458 ^ 2 * 6.957e8) * (180 * 3600) < 1.752 * 3.1415 := by norm_num
    linarith

theorem principe_within_error_bar : (pm 1.61 0.30).mem deflectionSun := by
  obtain ⟨a, b⟩ := deflection
  constructor
  · show (1.61 : ℝ) - 0.30 ≤ _; linarith
  · show _ ≤ (1.61 : ℝ) + 0.30; linarith

theorem sobral : deflectionSun < 1.98 - 0.12 ∧ (1.98 : ℝ) - 0.36 < deflectionSun ∧ deflectionSun < 1.98 + 0.36 := by
  obtain ⟨a, b⟩ := deflection
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem newton_excluded : deflectionSun / 2 < 1.98 - 0.36 := by
  obtain ⟨a, b⟩ := deflection
  linarith

end

end WikiPhysics.GeodesicBasics
