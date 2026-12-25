import WikiPhysics.Basic

/-!
# Kirpichev number (מספר קירפיצ'וב)

**No experimental axiom**: the slab-under-constant-flux solution is checked
analytically, and the steel-plate example numerically.

Checks for `θ_qs(Fo, X) = Ki (Fo + X²/2 − 1/6)`:
* `qs_time_deriv`, `qs_space_deriv`: `∂θ/∂Fo = Ki` and `∂²θ/∂X² = Ki`
  (so the heat equation holds), and `∂θ/∂X = Ki·X` gives `Ki` at the surface;
* `qs_mean_zero`: the antiderivative `X³/6 − X/6` of `X²/2 − 1/6` vanishes at
  0 and 1 (mean temperature `= Ki·Fo`, the energy balance);
* `surface_minus_centre`: `θ(1) − θ(0) = Ki/2`;
* `steel_example`: `qL/λ = 11.1…`, `Fo(60 s) = 7.2`, centre `≈ 78.1`, surface
  `≈ 83.7` K.
-/

namespace WikiPhysics.KirpichevNumber

noncomputable def θqs (Ki Fo X : ℝ) : ℝ := Ki * (Fo + X ^ 2 / 2 - 1 / 6)

theorem qs_time_deriv (Ki X Fo : ℝ) :
    HasDerivAt (fun F => θqs Ki F X) Ki Fo := by
  unfold θqs
  have h := ((hasDerivAt_id' Fo).add_const (X ^ 2 / 2 - 1 / 6)).const_mul Ki
  convert h using 1
  · funext F; ring
  · ring

theorem qs_space_deriv (Ki Fo X : ℝ) :
    HasDerivAt (fun Y => θqs Ki Fo Y) (Ki * X) X := by
  unfold θqs
  have h := (((hasDerivAt_pow 2 X).div_const 2).const_add Fo |>.sub_const (1 / 6)).const_mul Ki
  convert h using 1
  · funext Y; ring
  · push_cast; ring

theorem qs_space_second (Ki X : ℝ) : HasDerivAt (fun Y => Ki * Y) Ki X := by
  simpa using (hasDerivAt_id' X).const_mul Ki

theorem qs_mean_zero : ((1 : ℝ) ^ 3 / 6 - 1 / 6) - ((0 : ℝ) ^ 3 / 6 - 0 / 6) = 0 := by norm_num

theorem surface_minus_centre (Ki Fo : ℝ) : θqs Ki Fo 1 - θqs Ki Fo 0 = Ki / 2 := by
  unfold θqs; ring

theorem steel_example :
    (5e4 : ℝ) * 0.01 / 45 * (7.2 - 1 / 6) > 78.1 ∧ (5e4 : ℝ) * 0.01 / 45 * (7.2 - 1 / 6) < 78.2 ∧
    (5e4 : ℝ) * 0.01 / 45 * (7.2 + 1 / 2 - 1 / 6) > 83.7 ∧
    (5e4 : ℝ) * 0.01 / 45 * (7.2 + 1 / 2 - 1 / 6) < 83.8 ∧
    (1.2e-5 : ℝ) * 60 / 0.01 ^ 2 = 7.2 := by
  norm_num

end WikiPhysics.KirpichevNumber
