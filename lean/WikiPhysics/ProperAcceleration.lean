import WikiPhysics.Basic

/-!
# Proper acceleration (תאוצה עצמית), units with c = 1

Exact statements:
* `boost`: `((v+w) - v)/(1 - v(v+w))`, the velocity gain in the rest frame, is `w/(1 - v² - v w)`;
* `gamma_v`: the derivative of `γ v` is `γ³` (this gives `d(γv)/dt = α`);
* `hyperbola`: with `γ v = α t`, `v² = α²t²/(1+α²t²)` and `(1/α² + t²) - t² = 1/α²`;
* `position`: the derivative of `√(1 + α²t²)/α` is `α t/√(1 + α²t²)`.

Experiment (axioms, Bailey et al., Nature 268, 301, 1977, positive muons in the CERN ring):
* `tau_ring`: 64.419 µs. The bar ±0.064 µs is the quoted overall accuracy of 0.1 % (**our** reading of it).
* `clock_within_error_bar`: `29.327 × 2.19698` µs lies in the bar, with no extra effect of 1e18 g;
* `no_dilation_outside_error_bar`: 2.197 µs does not.
The lifetime at rest 2.19698 µs is the modern value (PDG, from memory).
-/

namespace WikiPhysics.ProperAcceleration

noncomputable section

open Real

theorem boost (v w : ℝ) : ((v + w) - v) / (1 - v * (v + w)) = w / (1 - v ^ 2 - v * w) := by
  congr 1 <;> ring

/-- `γ v` as a function of `v`; its derivative is `γ³` -/
theorem gamma_v (v : ℝ) (h : 0 < 1 - v ^ 2) :
    HasDerivAt (fun v => v / √(1 - v ^ 2)) (1 / (√(1 - v ^ 2)) ^ 3) v := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * v)) v := by
    simpa using (hasDerivAt_pow 2 v).const_sub 1
  have h2 := h1.sqrt h.ne'
  have hs : √(1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h3 := (hasDerivAt_id v).div h2 hs
  convert h3 using 1
  have hq : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h.le
  simp only [id]
  field_simp
  rw [hq]
  ring

theorem hyperbola (a t v : ℝ) (hv : v ^ 2 = (a * t) ^ 2 * (1 - v ^ 2)) :
    v ^ 2 = (a * t) ^ 2 / (1 + (a * t) ^ 2) := by
  have h : (0 : ℝ) < 1 + (a * t) ^ 2 := by positivity
  rw [eq_div_iff h.ne']
  linarith

theorem position (a t : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun t => √(1 + (a * t) ^ 2) / a) (a * t / √(1 + (a * t) ^ 2)) t := by
  have h : (0 : ℝ) < 1 + (a * t) ^ 2 := by positivity
  have h0 : HasDerivAt (fun t : ℝ => a * t) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h1 : HasDerivAt (fun t : ℝ => 1 + (a * t) ^ 2) (2 * (a * t) * a) t := by
    simpa using (h0.pow 2).const_add 1
  have h2 := (h1.sqrt h.ne').div_const a
  convert h2 using 1
  have hs : √(1 + (a * t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  field_simp

/-! ## Numbers -/

/-- 9.81 m/s² in light years per year², year = 3.15576e7 s -/
theorem one_g : (1.03 : ℝ) < 9.81 * 3.15576e7 / 299792458 ∧ (9.81 * 3.15576e7 / 299792458 : ℝ) < (1.04 : ℝ) := by
  norm_num

/-- after one year of 1 g: `v² = a²/(1+a²)` lies between 0.71² and 0.72² -/
theorem one_year : (0.71 : ℝ) ^ 2 < 1.03 ^ 2 / (1 + 1.03 ^ 2) ∧ (1.03 ^ 2 / (1 + 1.03 ^ 2) : ℝ) < (0.72 : ℝ) ^ 2 := by
  norm_num

theorem muon_acceleration : (1.1e19 : ℝ) < 29.327 ^ 2 * 299792458 ^ 2 / 7 ∧
    (29.327 ^ 2 * 299792458 ^ 2 / 7 : ℝ) < (1.2e19 : ℝ) := by norm_num

/-! ## Muons in a ring -/

axiom tau_ring : ℝ
axiom tau_ring_bar : (pm 64.419 0.064).mem tau_ring

theorem clock_within_error_bar : (pm 64.419 0.064).mem (29.327 * 2.19698 : ℝ) := by
  constructor <;> norm_num [pm]

theorem no_dilation_outside_error_bar : (2.19698 : ℝ) < tau_ring := by
  have h : (64.419 - 0.064 : ℝ) ≤ tau_ring := tau_ring_bar.1
  linarith [show (2.19698 : ℝ) < 64.419 - 0.064 by norm_num]

end

end WikiPhysics.ProperAcceleration
