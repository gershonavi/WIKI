import WikiPhysics.Basic

/-!
# Bypass transition (מעבר עוקף)

**No experimental axiom.** Bypass transition is described by empirical correlations
(Abu-Ghannam & Shaw 1980, Mayle 1991) that are themselves fits to many experiments; there
is no single published measurement with an error bar that a theory derives. The file
checks the exact mathematics and the arithmetic of the article:
* the lift-up model `v = v₀e^{-at}`, `u = -U' v₀ t e^{-at}`: the derivative of
  `t e^{-at}` is `e^{-at}(1 - at)`, and `a t e^{-at} ≤ e^{-1}` for all `t`, with equality at
  `t = 1/a` (so the largest streak is `U' v₀/(a e)`);
* the numerical gain of the worked example (`U' = 5000 s⁻¹`, `a = 37.011 s⁻¹`): between 49.6 and 49.8;
* Blasius conversions `Re_x = (Re_θ/0.664)²`: Mayle's `Re_θ = 400` at `Tu = 1 %` gives
  `Re_x ≈ 3.63 × 10⁵`; the Orr–Sommerfeld critical point `Re_δ* = 520` is `Re_x ≈ 9.13 × 10⁴`;
* Mayle's correlation `Re_θ = 400 Tu^{-5/8}` at `Tu = 3 %`: `Re_θ⁸ · 3⁵ = 400⁸` has its
  root between 201.3 and 201.4.
-/

namespace WikiPhysics.BypassTransition

open Real

/-- Derivative of the lift-up growth factor `t e^{-at}`. -/
theorem liftup_hasDerivAt (a t0 : ℝ) :
    HasDerivAt (fun t : ℝ => t * Real.exp (-a * t)) (Real.exp (-a * t0) * (1 - a * t0)) t0 := by
  have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a * 1) t0 := (hasDerivAt_id' t0).const_mul (-a)
  have h2 := h1.exp
  have h3 := (hasDerivAt_id' t0).mul h2
  convert h3 using 1
  ring

/-- The streak amplitude never exceeds its value at `t = 1/a`: `a t e^{-at} ≤ e^{-1}`. -/
theorem liftup_bound (a t : ℝ) : a * t * Real.exp (-(a * t)) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (a * t - 1)
  have h2 : Real.exp (a * t - 1) = Real.exp (a * t) * Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos := Real.exp_pos (-(a * t))
  have h3 : Real.exp (a * t) * Real.exp (-(a * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : a * t ≤ Real.exp (a * t) * Real.exp (-1) := by linarith
  calc a * t * Real.exp (-(a * t))
      ≤ (Real.exp (a * t) * Real.exp (-1)) * Real.exp (-(a * t)) :=
        mul_le_mul_of_nonneg_right h4 hpos.le
    _ = (Real.exp (a * t) * Real.exp (-(a * t))) * Real.exp (-1) := by ring
    _ = Real.exp (-1) := by rw [h3, one_mul]

/-- Equality at `t = 1/a`. -/
theorem liftup_max (a : ℝ) (ha : 0 < a) : a * (1 / a) * Real.exp (-(a * (1 / a))) = Real.exp (-1) := by
  have : a * (1 / a) = 1 := by field_simp
  rw [this, one_mul]

/-- Gain of the worked example, `U'/(a e)` with `U' = 5000`, `a = 37.011`. -/
theorem gain_example : (49.6:ℝ) < 5000 / (37.011 * Real.exp 1) ∧ 5000 / (37.011 * Real.exp 1) < 49.8 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hpos : 0 < 37.011 * Real.exp 1 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Blasius: `Re_x = (Re_θ/0.664)²` for Mayle's `Re_θ = 400` (Tu = 1 %). -/
theorem rex_tu1 : (362800:ℝ) < (400 / 0.664) ^ 2 ∧ (400 / 0.664:ℝ) ^ 2 < 363000 := by
  constructor <;> norm_num

/-- Critical point of the Orr–Sommerfeld equation, `Re_δ* = 520`, with `δ* = 1.7208 x/√Re_x`. -/
theorem rex_critical : (91300:ℝ) < (520 / 1.7208) ^ 2 ∧ (520 / 1.7208:ℝ) ^ 2 < 91320 := by
  constructor <;> norm_num

/-- Mayle's correlation at Tu = 3 %: the root of `x⁸ · 3⁵ = 400⁸` lies in (201.3, 201.4). -/
theorem mayle_tu3 : (201.3:ℝ) ^ 8 * 3 ^ 5 < 400 ^ 8 ∧ (400:ℝ) ^ 8 < 201.4 ^ 8 * 3 ^ 5 := by
  constructor <;> norm_num

/-- Laminar transition Reynolds number at Tu = 3 %: `(201.3/0.664)² ≈ 9.19 × 10⁴`. -/
theorem rex_tu3 : (91900:ℝ) < (201.3 / 0.664) ^ 2 ∧ (201.3 / 0.664:ℝ) ^ 2 < 92000 := by
  constructor <;> norm_num

end WikiPhysics.BypassTransition
