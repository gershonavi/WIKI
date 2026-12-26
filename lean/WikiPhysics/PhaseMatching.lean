import WikiPhysics.Basic

/-!
# Phase matching in nonlinear optics (התאמת פאזה)

**No experimental axiom**: the coupled-wave result and the KDP numbers
(refractive indices are handbook inputs) are checked.

* `phase_factor`: `|e^{ix} − 1|² = 4 sin²(x/2)` (gives the `sinc²` law);
* `coherence_length`: `1.064/(4·(1.5129 − 1.4942)) ∈ (14.2, 14.3)` μm;
* `kdp_type_I`: `(1/1.4942² − 1/1.5129²)/(1/1.4709² − 1/1.5129²) ∈ (0.434, 0.436)`
  (= `sin²θ_m`, `θ_m ≈ 41.3°`);
* `qpm_factor`: `(2/π)² ∈ (0.405, 0.406)`.
-/

namespace WikiPhysics.PhaseMatching

open Complex

theorem phase_factor (x : ℝ) :
    Complex.normSq (Complex.exp (x * I) - 1) = 4 * Real.sin (x / 2) ^ 2 := by
  rw [Complex.exp_mul_I]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul, Real.cos_sq']; ring_nf
  have h2 := Real.sin_sq_add_cos_sq x
  nlinarith [h1, h2]

theorem coherence_length :
    (14.2 : ℝ) < 1.064 / (4 * (1.5129 - 1.4942)) ∧ (1.064 / (4 * (1.5129 - 1.4942)) : ℝ) < 14.3 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem kdp_type_I :
    (0.434 : ℝ) < (1 / 1.4942 ^ 2 - 1 / 1.5129 ^ 2) / (1 / 1.4709 ^ 2 - 1 / 1.5129 ^ 2) ∧
    ((1 / 1.4942 ^ 2 - 1 / 1.5129 ^ 2) / (1 / 1.4709 ^ 2 - 1 / 1.5129 ^ 2) : ℝ) < 0.436 := by
  norm_num

theorem qpm_factor : 0.405 < (2 / Real.pi) ^ 2 ∧ (2 / Real.pi) ^ 2 < 0.406 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  rw [div_pow]
  have hp2 : 0 < Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp2]; nlinarith
  · rw [div_lt_iff₀ hp2]; nlinarith

end WikiPhysics.PhaseMatching
