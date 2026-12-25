import Mathlib

/-!
# Boycott effect (enhanced sedimentation in an inclined vessel)

Ponder–Nakamura–Kuroda (PNK) kinematic model for a 2D channel of perpendicular
width `b`, walls tilted by angle θ from the vertical (`s = sin θ`), particles
settling vertically at speed `v0`. The vertical height `h` of the suspension obeys
`dh/dt = -v0 (1 + h s / b)`.

No experimental axiom: this file checks the model's closed-form solution,
its clarification time, that the inclined vessel always clears faster than
the vertical one, and the numerical enhancement factor used in the article.
-/

namespace WikiPhysics.BoycottEffect

open Real

/-- Closed-form height of the suspension in the PNK model. -/
noncomputable def height (h0 b s v0 t : ℝ) : ℝ :=
  (h0 + b / s) * Real.exp (-(v0 * s / b) * t) - b / s

theorem height_zero (h0 b s v0 : ℝ) : height h0 b s v0 0 = h0 := by
  simp [height]

/-- The closed form solves the PNK equation `dh/dt = -v0 (1 + h s / b)`. -/
theorem height_hasDerivAt (h0 b s v0 t : ℝ) (hb : b ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (height h0 b s v0)
      (-v0 * (1 + height h0 b s v0 t * s / b)) t := by
  have h1 : HasDerivAt (fun t => -(v0 * s / b) * t) (-(v0 * s / b)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(v0 * s / b))
  have h2 := (h1.exp).const_mul (h0 + b / s)
  have h3 := h2.sub_const (b / s)
  unfold height
  convert h3 using 1
  field_simp
  ring

/-- Clarification time `T = b/(v0 s) · log(1 + h0 s / b)`. -/
noncomputable def clearTime (h0 b s v0 : ℝ) : ℝ :=
  b / (v0 * s) * Real.log (1 + h0 * s / b)

theorem height_clearTime (h0 b s v0 : ℝ) (hb : 0 < b) (hs : 0 < s) (hv : 0 < v0)
    (hh : 0 ≤ h0) : height h0 b s v0 (clearTime h0 b s v0) = 0 := by
  unfold height clearTime
  have hpos : 0 < 1 + h0 * s / b := by positivity
  have hexp : -(v0 * s / b) * (b / (v0 * s) * Real.log (1 + h0 * s / b))
      = -Real.log (1 + h0 * s / b) := by
    field_simp
  rw [hexp, Real.exp_neg, Real.exp_log hpos]
  field_simp
  ring

/-- The inclined vessel clears strictly faster than the vertical one (`T0 = h0/v0`). -/
theorem clearTime_lt_vertical (h0 b s v0 : ℝ) (hb : 0 < b) (hs : 0 < s) (hv : 0 < v0)
    (hh : 0 < h0) : clearTime h0 b s v0 < h0 / v0 := by
  unfold clearTime
  have hx : 0 < h0 * s / b := by positivity
  have hlog : Real.log (1 + h0 * s / b) < h0 * s / b := by
    have := Real.log_lt_sub_one_of_pos (by linarith : (0:ℝ) < 1 + h0 * s / b)
      (by intro h; linarith)
    linarith
  have hk : 0 < b / (v0 * s) := by positivity
  calc b / (v0 * s) * Real.log (1 + h0 * s / b)
      < b / (v0 * s) * (h0 * s / b) := by exact mul_lt_mul_of_pos_left hlog hk
    _ = h0 / v0 := by field_simp

/-- Instantaneous enhancement factor `1 + h s / b` at h = 20 cm, b = 1 cm, θ = 45°:
between 15.1 and 15.2. -/
theorem enhancement_45deg :
    15.1 < 1 + 20 * Real.sin (π / 4) / 1 ∧ 1 + 20 * Real.sin (π / 4) / 1 < 15.2 := by
  rw [Real.sin_pi_div_four]
  have h2 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- At θ = 30° (s = 1/2), h0 = 20 cm, b = 1 cm, the PNK clarification time is
`2 log 11` (in units of cm / v0), which is below the vertical value 20. -/
theorem clearTime_30deg (v0 : ℝ) (hv : 0 < v0) :
    clearTime 20 1 (1/2) v0 = 2 * Real.log 11 / v0 := by
  unfold clearTime
  norm_num
  field_simp
  try ring

end WikiPhysics.BoycottEffect
