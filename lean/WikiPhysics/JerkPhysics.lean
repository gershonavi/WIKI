import WikiPhysics.Basic

/-!
# Jerk — טלטלה (פיזיקה)

Checks of the derivations and worked numbers in the article.

* `circle_jerk`: for `x = r cos ωt` the third derivative is `−ω²` times the first (one component);
* `frenet_tangent`, `frenet_normal`: collecting the terms of the derivative of `v̇T + κv²N`;
* `clothoid_length`, `transition_ratio`: 83.33³/(4000·0.4) lies in (361, 362.5) m, and 1.2³ = 1.728;
* `lift_time`: `2tₐ + (h − v tₐ)/v = h/v + v/a + a/j` with `tₐ = v/a + a/j`, and 15.5 s in the example;
* `min_jerk_velocity`, `min_jerk_accel`: derivatives of `10τ³ − 15τ⁴ + 6τ⁵`; `min_jerk_boundary`, `min_jerk_peak`;
* `residual`: `sin ωt − sin ω(t−t_r) = 2 cos(ω(t − t_r/2)) sin(ωt_r/2)`; `step_response` solves `x'' = ω²(X − x)`;
  `residual_example`: 1/(1.5π) ∈ (0.212, 0.213);
* `lcdm_accel`, `lcdm_jerk`: in flat ΛCDM the jerk parameter is 1;
* `radiation_time`: e²/(6πε₀m_e c³) ∈ (6.2, 6.3)·10⁻²⁴ s.

**No experimental axiom.** The comfort limits quoted are design recommendations, not measurements with an
uncertainty; the chaotic behaviour of Sprott's equation is a numerical result shown in the figure and is not proved.
-/

namespace WikiPhysics.JerkPhysics

open Real

noncomputable section

theorem circle_jerk (r ω t : ℝ) :
    HasDerivAt (fun s => r * Real.cos (ω * s)) (-(r * ω * Real.sin (ω * t))) t ∧
    HasDerivAt (fun s => -(r * ω * Real.sin (ω * s))) (-(ω ^ 2) * (r * Real.cos (ω * t))) t ∧
    HasDerivAt (fun s => -(ω ^ 2) * (r * Real.cos (ω * s))) (-(ω ^ 2) * -(r * ω * Real.sin (ω * t))) t := by
  have l : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h1 : HasDerivAt (fun s => r * Real.cos (ω * s)) (-(r * ω * Real.sin (ω * t))) t := by
    refine (l.cos.const_mul r).congr_deriv ?_
    ring
  refine ⟨h1, ?_, h1.const_mul _⟩
  refine ((l.sin.const_mul (r * ω)).neg).congr_deriv ?_
  ring

/-- Coefficients of `T` and `N` in `d/dt (v̇ T + κv² N)` with `T' = κvN`, `N' = −κvT`. -/
theorem frenet_tangent (v vd vdd κ : ℝ) : vdd + κ * v ^ 2 * (-(κ * v)) = vdd - κ ^ 2 * v ^ 3 := by ring

theorem frenet_normal (v vd κ κd : ℝ) :
    vd * (κ * v) + (κd * v ^ 2 + κ * (2 * v * vd)) = 3 * κ * v * vd + κd * v ^ 2 := by ring

theorem clothoid_length :
    361 < ((300 : ℝ) / 3.6) ^ 3 / (4000 * 0.4) ∧ ((300 : ℝ) / 3.6) ^ 3 / (4000 * 0.4) < 362.5 := by
  constructor <;> norm_num

theorem transition_ratio : (360 / 300 : ℝ) ^ 3 = 1.728 := by norm_num

theorem lift_time (h v a j : ℝ) (hv : v ≠ 0) :
    2 * (v / a + a / j) + (h - v * (v / a + a / j)) / v = h / v + v / a + a / j := by
  have e : (h - v * (v / a + a / j)) / v = h / v - (v / v) * (v / a + a / j) := by ring
  rw [e, div_self hv]; ring

theorem lift_example : (30 : ℝ) / 2.5 + 2.5 / 1 + 1 / 1 = 15.5 ∧ (2.5 : ℝ) * 3.5 / 2 = 4.375 := by
  constructor <;> norm_num

theorem min_jerk_velocity (τ : ℝ) :
    HasDerivAt (fun s : ℝ => 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) (30 * τ ^ 2 * (1 - τ) ^ 2) τ := by
  have h := (((hasDerivAt_pow 3 τ).const_mul 10).sub ((hasDerivAt_pow 4 τ).const_mul 15)).add
    ((hasDerivAt_pow 5 τ).const_mul 6)
  refine h.congr_deriv ?_
  norm_num; ring

theorem min_jerk_accel (τ : ℝ) :
    HasDerivAt (fun s : ℝ => 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4) (60 * τ * (1 - τ) * (1 - 2 * τ)) τ := by
  have h := (((hasDerivAt_pow 2 τ).const_mul 30).sub ((hasDerivAt_pow 3 τ).const_mul 60)).add
    ((hasDerivAt_pow 4 τ).const_mul 30)
  refine h.congr_deriv ?_
  norm_num; ring

theorem min_jerk_expand (τ : ℝ) : 30 * τ ^ 2 * (1 - τ) ^ 2 = 30 * τ ^ 2 - 60 * τ ^ 3 + 30 * τ ^ 4 := by ring

theorem min_jerk_boundary : (10 : ℝ) * 1 ^ 3 - 15 * 1 ^ 4 + 6 * 1 ^ 5 = 1 := by norm_num

theorem min_jerk_peak (τ : ℝ) :
    (30 : ℝ) * (1 / 2) ^ 2 * (1 - 1 / 2) ^ 2 = 1.875 ∧
    (0 ≤ τ → τ ≤ 1 → 30 * τ ^ 2 * (1 - τ) ^ 2 ≤ 1.875) := by
  refine ⟨by norm_num, fun h0 h1 => ?_⟩
  have a : τ * (1 - τ) ≤ 1 / 4 := by nlinarith [sq_nonneg (τ - 1 / 2)]
  have b : 0 ≤ τ * (1 - τ) := mul_nonneg h0 (by linarith)
  have e : 30 * τ ^ 2 * (1 - τ) ^ 2 = 30 * (τ * (1 - τ)) ^ 2 := by ring
  rw [e]; nlinarith

theorem residual (ω t tr : ℝ) :
    Real.sin (ω * t) - Real.sin (ω * (t - tr))
      = 2 * Real.cos (ω * (t - tr / 2)) * Real.sin (ω * tr / 2) := by
  have e1 : ω * t = ω * (t - tr / 2) + ω * tr / 2 := by ring
  have e2 : ω * (t - tr) = ω * (t - tr / 2) - ω * tr / 2 := by ring
  rw [e1, e2, Real.sin_add, Real.sin_sub]
  have e3 : ω * (t - tr / 2) + ω * tr / 2 - ω * tr / 2 = ω * (t - tr / 2) := by ring
  first | ring | (rw [e3]; ring)

theorem step_response (X ω t : ℝ) :
    HasDerivAt (fun s => X * (1 - Real.cos (ω * s))) (X * ω * Real.sin (ω * t)) t ∧
    HasDerivAt (fun s => X * ω * Real.sin (ω * s)) (ω ^ 2 * (X - X * (1 - Real.cos (ω * t)))) t := by
  have l : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  constructor
  · refine ((l.cos.const_sub 1).const_mul X).congr_deriv ?_
    ring
  · refine (l.sin.const_mul (X * ω)).congr_deriv ?_
    ring

theorem residual_example : 0.212 < 1 / (1.5 * π) ∧ 1 / (1.5 * π) < 0.213 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 1.5 * π := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- `(ȧ²)' = 2ȧä`: derivative of `Ω_m/a + Ω_Λ a²` with respect to `a` is `2(−Ω_m/(2a²) + Ω_Λ a)`. -/
theorem lcdm_accel (m L a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun s : ℝ => m * s⁻¹ + L * s ^ 2) (2 * (-(1 / 2) * m * (a ^ 2)⁻¹ + L * a)) a := by
  have h := ((hasDerivAt_inv ha).const_mul m).add ((hasDerivAt_pow 2 a).const_mul L)
  refine h.congr_deriv ?_
  norm_num; ring

/-- `(dä/da)·ȧ/(aH³)` with `dä/da = H² = m/a³ + L` and `ȧ = aH` equals 1. -/
theorem lcdm_jerk (a H : ℝ) (ha : a ≠ 0) (hH : H ≠ 0) : H ^ 2 * (a * H) / (a * H ^ 3) = 1 := by
  rw [div_eq_one_iff_eq (mul_ne_zero ha (pow_ne_zero 3 hH))]; ring

theorem radiation_time :
    6.2e-24 < (1.602176634e-19 : ℝ) ^ 2 / (6 * π * 8.8541878e-12 * 9.1093837e-31 * 299792458 ^ 3) ∧
    (1.602176634e-19 : ℝ) ^ 2 / (6 * π * 8.8541878e-12 * 9.1093837e-31 * 299792458 ^ 3) < 6.3e-24 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 6 * π * 8.8541878e-12 * 9.1093837e-31 * 299792458 ^ 3 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith

end

end WikiPhysics.JerkPhysics
