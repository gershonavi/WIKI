import Mathlib

/-!
# Phase velocity — מהירות פאזה

* `crest`: along x = (ω/k)t the phase kx − ωt is zero for all t.
* `two_waves`: the sum of two cosines is envelope × carrier.
* `group_from_phase`: if v is differentiable at k, d(k·v(k))/dk = v + k·v′.
* `deep_water`: d√(gk)/dk = ½·√(gk)/k: the group velocity is half the phase velocity.
* `waveguide`: ω² = ω_c² + c²k² gives, for the slope s with 2ωs = 2c²k, (ω/k)·s = c².
* `swell`: √(9.80665·100/(2π)) is between 12.49 and 12.50 m/s; `wr90`: √(1−0.6557²) is between 0.755 and 0.756.
* `glass`: 1.5168 + 0.5876·0.0418 is between 1.5413 and 1.5414; `de_broglie`: (γmc²)/(γmv) = c²/v.
No experimental axiom: g and the refractive data are entered as plain numbers.
-/

namespace WikiPhysics.PhaseVelocity

noncomputable section

open Real

theorem crest (k w t : ℝ) (hk : k ≠ 0) : k * (w / k * t) - w * t = 0 := by
  have : k * (w / k * t) = k * (w / k) * t := by ring
  rw [this, mul_div_cancel₀ _ hk]; ring

lemma sum_diff (P Q : ℝ) : Real.cos (P + Q) + Real.cos (P - Q) = 2 * Real.cos Q * Real.cos P := by
  rw [Real.cos_add, Real.cos_sub]; ring

theorem two_waves (k1 k2 w1 w2 x t : ℝ) :
    Real.cos (k1 * x - w1 * t) + Real.cos (k2 * x - w2 * t)
      = 2 * Real.cos ((k1 - k2) / 2 * x - (w1 - w2) / 2 * t)
          * Real.cos ((k1 + k2) / 2 * x - (w1 + w2) / 2 * t) := by
  have a : k1 * x - w1 * t = ((k1 + k2) / 2 * x - (w1 + w2) / 2 * t)
      + ((k1 - k2) / 2 * x - (w1 - w2) / 2 * t) := by ring
  have b : k2 * x - w2 * t = ((k1 + k2) / 2 * x - (w1 + w2) / 2 * t)
      - ((k1 - k2) / 2 * x - (w1 - w2) / 2 * t) := by ring
  rw [a, b]; exact sum_diff _ _

theorem group_from_phase (v : ℝ → ℝ) (v' k : ℝ) (h : HasDerivAt v v' k) :
    HasDerivAt (fun k => k * v k) (v k + k * v') k := by
  have := (hasDerivAt_id k).mul h
  simpa using this

theorem deep_water (g k : ℝ) (hg : 0 < g) (hk : 0 < k) :
    HasDerivAt (fun k => Real.sqrt (g * k)) (Real.sqrt (g * k) / k / 2) k := by
  have h1 : HasDerivAt (fun k : ℝ => g * k) g k := by
    simpa using (hasDerivAt_id k).const_mul g
  have hp : 0 < g * k := mul_pos hg hk
  have h2 := h1.sqrt hp.ne'
  have e : Real.sqrt (g * k) / k / 2 = g / (2 * Real.sqrt (g * k)) := by
    have hs : 0 < Real.sqrt (g * k) := Real.sqrt_pos.mpr hp
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    have : Real.sqrt (g * k) * Real.sqrt (g * k) = g * k := Real.mul_self_sqrt hp.le
    linear_combination 2 * this
  rw [e]; exact h2

theorem waveguide (w k s c : ℝ) (hk : k ≠ 0) (h : 2 * w * s = 2 * c ^ 2 * k) : w / k * s = c ^ 2 := by
  rw [div_mul_eq_mul_div, div_eq_iff hk]; linarith

theorem swell : 12.49 < Real.sqrt (9.80665 * 100 / (2 * π)) ∧
    Real.sqrt (9.80665 * 100 / (2 * π)) < 12.50 := by
  have a : (3.1415 : ℝ) < π := by have := Real.pi_gt_d4; linarith
  have b : π < 3.1416 := Real.pi_lt_d4
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by linarith)]; first | linarith | (norm_num; linarith)
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]; first | linarith | (norm_num; linarith)

theorem wr90 : (0.755 : ℝ) < Real.sqrt (1 - 0.6557 ^ 2) ∧ Real.sqrt (1 - 0.6557 ^ 2) < 0.756 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem glass : (1.5413 : ℝ) < 1.5168 + 0.5876 * 0.0418 ∧ 1.5168 + 0.5876 * 0.0418 < (1.5414 : ℝ) := by
  constructor <;> norm_num

theorem de_broglie (g m v c : ℝ) (hg : g ≠ 0) (hm : m ≠ 0) (hv : v ≠ 0) :
    (g * m * c ^ 2) / (g * m * v) = c ^ 2 / v :=
  mul_div_mul_left _ _ (mul_ne_zero hg hm)

end

end WikiPhysics.PhaseVelocity
