import WikiPhysics.Basic

/-!
# Blue sky catastrophe (קטסטרופת השמיים הכחולים)

**No experimental axiom.**  The blue sky catastrophe is a theorem about
families of vector fields; the cited applications (double-diffusive
convection, neuron models) are numerical studies, so there is no measured
value to compare with.  The file checks the scaling laws used in the article:

* the bottleneck passage time: `x ↦ arctan(x/√μ)/√μ` is an antiderivative
  of `1/(μ + x²)`, and the passage time `(2/√μ) arctan(L/√μ)` is below
  `π/√μ` for every `L` (the `μ^(-1/2)` law);
* the circle model `φ' = 1 + μ − cos φ`: `(1+μ)² − 1 = μ(2+μ)`, and its
  period `2π/√(μ(2+μ))` is at most `π√2/√μ`;
* the example `μ = 10⁻⁴`: `π/√μ = 100π`, which exceeds the homoclinic
  (logarithmic) time `−ln μ`.
-/

namespace WikiPhysics.BlueSkyCatastrophe

/-- Antiderivative of the bottleneck speed `1/(μ + x²)`. -/
theorem passage_deriv (μ x : ℝ) (hμ : 0 < μ) :
    HasDerivAt (fun y => Real.arctan (y / Real.sqrt μ) / Real.sqrt μ) (1 / (μ + x ^ 2)) x := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hss : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have h1 : HasDerivAt (fun y => y / Real.sqrt μ) (1 / Real.sqrt μ) x := by
    simpa using (hasDerivAt_id x).div_const (Real.sqrt μ)
  have h2 := (Real.hasDerivAt_arctan (x / Real.sqrt μ)).comp x h1
  have h3 := h2.div_const (Real.sqrt μ)
  convert h3 using 1
  field_simp
  rw [hss]
  ring

/-- The passage time through the bottleneck is below `π/√μ`. -/
theorem passage_time_bound (μ L : ℝ) (hμ : 0 < μ) :
    2 / Real.sqrt μ * Real.arctan (L / Real.sqrt μ) < Real.pi / Real.sqrt μ := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have h := Real.arctan_lt_pi_div_two (L / Real.sqrt μ)
  have : 2 / Real.sqrt μ * Real.arctan (L / Real.sqrt μ) = 2 * Real.arctan (L / Real.sqrt μ) / Real.sqrt μ := by ring
  rw [this, div_lt_div_iff_of_pos_right hs]
  linarith

/-- Circle model: `(1+μ)² − 1 = μ(2+μ)`. -/
theorem circle_discriminant (μ : ℝ) : (1 + μ) ^ 2 - 1 = μ * (2 + μ) := by ring

/-- Circle model period is at most `π√2/√μ`. -/
theorem circle_period_bound (μ : ℝ) (hμ : 0 < μ) :
    2 * Real.pi / Real.sqrt (μ * (2 + μ)) ≤ Real.pi * Real.sqrt 2 / Real.sqrt μ := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hm : Real.sqrt (μ * (2 + μ)) = Real.sqrt μ * Real.sqrt (2 + μ) :=
    Real.sqrt_mul hμ.le _
  have hge : Real.sqrt 2 ≤ Real.sqrt (2 + μ) := Real.sqrt_le_sqrt (by linarith)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hm, div_le_div_iff₀ (by positivity) hs]
  have hpi := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left hge (le_of_lt (mul_pos hpi h2)), mul_pos hpi hs]

/-- Example `μ = 10⁻⁴`: `√μ = 1/100`, so the bottleneck time is `100π`. -/
theorem example_sqrt : Real.sqrt (1e-4 : ℝ) = 1 / 100 := by
  rw [show (1e-4 : ℝ) = (1/100) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- ... which is far longer than the homoclinic time `−ln μ = 4 ln 10`. -/
theorem blue_sky_beats_homoclinic : -Real.log (1e-4 : ℝ) < Real.pi / Real.sqrt 1e-4 := by
  rw [example_sqrt]
  have hl : Real.log (1e-4 : ℝ) = -(4 * Real.log 10) := by
    rw [show (1e-4 : ℝ) = (10 ^ 4)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hl]
  have h10 : Real.log 10 ≤ 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hp := Real.pi_gt_three
  have : Real.pi / (1 / 100) = 100 * Real.pi := by field_simp
  rw [this]
  linarith

end WikiPhysics.BlueSkyCatastrophe
