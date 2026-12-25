import Mathlib

/-!
# Dynamic factor (dynamic amplification factor)

No experimental axiom: the file checks the model results of the article —
suddenly applied load (factor 2), falling weight (`1 + √(1 + 2h/δ_st)`),
harmonic forcing at resonance with damping ratio ζ = 0.05 (factor 10),
and the worked beam example (factor exactly 12).
-/

namespace WikiPhysics.DynamicFactor

open Real

/-- Response to a suddenly applied constant force `F` (from rest). -/
noncomputable def xs (F k ω t : ℝ) : ℝ := F / k * (1 - Real.cos (ω * t))

noncomputable def vs (F k ω t : ℝ) : ℝ := F / k * (ω * Real.sin (ω * t))

theorem xs_deriv (F k ω t : ℝ) : HasDerivAt (xs F k ω) (vs F k ω t) t := by
  have h1 : HasDerivAt (fun t => ω * t) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h2 := ((h1.cos).const_sub 1).const_mul (F / k)
  unfold xs vs
  convert h2 using 1
  ring

theorem vs_deriv (F k ω t : ℝ) :
    HasDerivAt (vs F k ω) (F / k * (ω ^ 2 * Real.cos (ω * t))) t := by
  have h1 : HasDerivAt (fun t => ω * t) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h2 := ((h1.sin).const_mul ω).const_mul (F / k)
  unfold vs
  convert h2 using 1
  ring

/-- With `m ω² = k`, the motion obeys `m x'' + k x = F`. -/
theorem sudden_eom (F k m ω t : ℝ) (hk : k ≠ 0) (hω : m * ω ^ 2 = k) :
    m * (F / k * (ω ^ 2 * Real.cos (ω * t))) + k * xs F k ω t = F := by
  unfold xs
  have : m * (F / k * (ω ^ 2 * Real.cos (ω * t))) = F / k * (m * ω ^ 2) * Real.cos (ω * t) := by
    ring
  rw [this, hω]
  field_simp
  ring

/-- The deflection never exceeds twice the static value `F/k` ... -/
theorem sudden_le_two (F k ω t : ℝ) (h : 0 ≤ F / k) : xs F k ω t ≤ 2 * (F / k) := by
  unfold xs
  have := Real.neg_one_le_cos (ω * t)
  nlinarith

/-- ... and reaches it at `t = π/ω`: dynamic factor 2. -/
theorem sudden_max (F k ω : ℝ) (hω : ω ≠ 0) : xs F k ω (π / ω) = 2 * (F / k) := by
  unfold xs
  rw [show ω * (π / ω) = π by field_simp, Real.cos_pi]
  ring

/-- Falling weight: `δ = δ_st (1 + s)` with `s² δ_st = δ_st + 2h` satisfies the
energy balance `½ k δ² = k δ_st (h + δ)` (i.e. `m g (h + δ)` with `k δ_st = m g`). -/
theorem drop_energy (k d h s : ℝ) (hs : s ^ 2 * d = d + 2 * h) :
    (1/2) * k * (d * (1 + s)) ^ 2 = k * d * (h + d * (1 + s)) := by
  linear_combination (1/2 * k * d) * hs

/-- Worked beam: δ_st = P L³ / (48 E I) = 1/1200 m for P = 1 kN, L = 2 m,
E = 200 GPa, I = 10⁻⁶ m⁴. -/
theorem beam_static : (1000:ℝ) * 2 ^ 3 / (48 * 200000000000 * (1 / 1000000)) = 1 / 1200 := by
  norm_num

/-- Drop height 5 cm: dynamic factor `1 + √(1 + 2·0.05·1200) = 1 + √121 = 12`. -/
theorem beam_factor : 1 + Real.sqrt (1 + 2 * (5 / 100) / (1 / 1200 : ℝ)) = 12 := by
  have h : (1 + 2 * (5 / 100) / (1 / 1200 : ℝ)) = 11 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Harmonic forcing: amplification `1/√((1-r²)² + (2ζr)²)` at r = 1, ζ = 1/20 is 10. -/
theorem resonance_factor :
    1 / Real.sqrt ((1 - (1:ℝ) ^ 2) ^ 2 + (2 * (1 / 20) * 1) ^ 2) = 10 := by
  have h : ((1 - (1:ℝ) ^ 2) ^ 2 + (2 * (1 / 20) * 1) ^ 2) = (1 / 10) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- A static load placed gently (h = 0) still gives factor `1 + √1 = 2`. -/
theorem drop_zero_height (d : ℝ) (hd : d ≠ 0) : 1 + Real.sqrt (1 + 2 * 0 / d) = 2 := by
  simp
  norm_num

end WikiPhysics.DynamicFactor
