import Mathlib

/-!
# Ricci flow — זרימת ריצ'י

* `sphere_solution`: r₀² − 2(n−1)t has time derivative −2(n−1).
* `sphere_extinction`, `sphere_example`: it vanishes at r₀²/(2(n−1)); for n = 3, r₀ = 2 the radius is 1
  at t = 3/4.
* `area_sphere`: A₀ − 8πt with A₀ = 4πr₀² equals 4π(r₀² − 2t).
* `cauchy_schwarz_three`: (a+b+c)² ≤ 3(a²+b²+c²), the step behind |Ric|² ≥ R²/n for n = 3.
* `curvature_ode`: y = R₀/(1 − cR₀t) satisfies y' = c y².
* `bound_is_sharp`: n/(2R₀) with R₀ = n(n−1)/r₀² equals r₀²/(2(n−1)).
* `cigar_curvature`: the algebra giving K = 2/(1+r²).
* `neck_time`: a neck of radius 0.2 closes at t = 0.02.

No experimental axiom: the subject is mathematical. Hamilton's and Perelman's theorems, surgery and
the Poincaré conjecture are described in the article and are not formalised here.
-/

namespace WikiPhysics.RicciFlow

noncomputable section

open Real

def rsq (r0 n t : ℝ) : ℝ := r0 ^ 2 - 2 * (n - 1) * t

theorem sphere_solution (r0 n t : ℝ) : HasDerivAt (rsq r0 n) (-(2 * (n - 1))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * (n - 1) * t) (2 * (n - 1)) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * (n - 1))
  exact h1.const_sub (r0 ^ 2)

theorem sphere_extinction (r0 n : ℝ) (h : n ≠ 1) : rsq r0 n (r0 ^ 2 / (2 * (n - 1))) = 0 := by
  have h1 : 2 * (n - 1) ≠ 0 := by
    have : n - 1 ≠ 0 := sub_ne_zero.mpr h
    exact mul_ne_zero two_ne_zero this
  unfold rsq
  rw [mul_div_cancel₀ _ h1]; ring

theorem sphere_example : rsq 2 3 (3 / 4) = 1 ^ 2 ∧ rsq 2 3 1 = 0 := by
  unfold rsq; constructor <;> norm_num

theorem area_sphere (r0 t : ℝ) : 4 * π * r0 ^ 2 - 4 * π * 2 * t = 4 * π * rsq r0 2 t := by
  unfold rsq; ring

theorem cauchy_schwarz_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem curvature_ode (R0 c t : ℝ) (h : 1 - c * R0 * t ≠ 0) :
    HasDerivAt (fun t => R0 / (1 - c * R0 * t)) (c * (R0 / (1 - c * R0 * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => c * R0 * t) (c * R0) t := by
    simpa using (hasDerivAt_id t).const_mul (c * R0)
  have h2 : HasDerivAt (fun t : ℝ => 1 - c * R0 * t) (-(c * R0)) t := h1.const_sub 1
  have h3 := (hasDerivAt_const t R0).div h2 h
  exact h3.congr_deriv (by rw [div_pow]; ring)

theorem bound_is_sharp (n r0 : ℝ) (h0 : n ≠ 0) (h1 : n - 1 ≠ 0) (hr : r0 ≠ 0) :
    n / (2 * (n * (n - 1) / r0 ^ 2)) = r0 ^ 2 / (2 * (n - 1)) := by
  first | (field_simp; ring) | field_simp

/-- K = −e^{−2u}∇²u with e^{−2u} = 1 + s and ∇²u = −2/(1+s)², where s = r² -/
theorem cigar_curvature (s : ℝ) (h : 0 ≤ s) : -(1 + s) * (-2 / (1 + s) ^ 2) = 2 / (1 + s) := by
  have : 1 + s ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

theorem neck_time : (0.2 : ℝ) ^ 2 - 2 * 0.02 = 0 := by norm_num

end

end WikiPhysics.RicciFlow
