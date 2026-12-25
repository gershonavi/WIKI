import WikiPhysics.Basic

/-!
# Temperature (Matsubara) Green's functions (פונקציות גרין בטמפרטורה סופית)

**No experimental axiom**: the formalism's identities are checked.

* `fermion_frequency`: `exp(i (2n+1) π) = −1` (antiperiodicity fixes `ω_n`);
* `boson_frequency`: `exp(i 2n π) = 1`;
* `pair_sum`: `1/(iω − ξ) + 1/(−iω − ξ) = −2ξ/(ω² + ξ²)` for `ξ ≠ 0`;
* `occupation_identity`: `(1 − f)(1 + e^{−x}) = 1` with `f = 1/(eˣ + 1)`;
* `fermi_tanh`: `(1 − (e^y − e^{−y})/(e^y + e^{−y}))/2 = 1/(e^{2y} + 1)`;
* `one_term`: `0.5 − 0.5·2/((π/2)² + 1) ∈ (0.211, 0.212)`.
-/

namespace WikiPhysics.MatsubaraGreen

open Complex

theorem fermion_frequency (n : ℤ) : Complex.exp (I * ((2 * n + 1) * Real.pi)) = -1 := by
  have : I * ((2 * n + 1) * Real.pi) = (n : ℂ) * (2 * Real.pi * I) + Real.pi * I := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring

theorem boson_frequency (n : ℤ) : Complex.exp (I * (2 * n * Real.pi)) = 1 := by
  have : I * (2 * n * Real.pi) = (n : ℂ) * (2 * Real.pi * I) := by ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem pair_sum (ω ξ : ℝ) (hξ : ξ ≠ 0) :
    1 / (I * ω - ξ) + 1 / (-(I * ω) - ξ) = -2 * ξ / ((ω : ℂ) ^ 2 + ξ ^ 2) := by
  have h1 : I * ω - ξ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hξ (by linarith)
  have h2 : -(I * ω) - ξ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hξ (by linarith)
  have h3 : (ω : ℂ) ^ 2 + ξ ^ 2 ≠ 0 := by
    have : (ω : ℂ) ^ 2 + ξ ^ 2 = ((ω ^ 2 + ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_ne_zero]; positivity
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  ring_nf; rw [Complex.I_sq]; ring

theorem occupation_identity (x : ℝ) :
    (1 - 1 / (Real.exp x + 1)) * (1 + Real.exp (-x)) = 1 := by
  have hx := Real.exp_pos x
  rw [Real.exp_neg]
  field_simp
  ring

theorem fermi_tanh (y : ℝ) :
    (1 - (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y))) / 2 = 1 / (Real.exp (2 * y) + 1) := by
  have hy := Real.exp_pos y
  have e2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [← Real.exp_add]; ring_nf
  rw [Real.exp_neg, e2]
  field_simp
  ring

theorem one_term :
    0.211 < 0.5 - 0.5 * 2 / ((Real.pi / 2) ^ 2 + 1) ∧ 0.5 - 0.5 * 2 / ((Real.pi / 2) ^ 2 + 1) < 0.212 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hd : 0 < (Real.pi / 2) ^ 2 + 1 := by positivity
  constructor
  · have : 0.5 * 2 / ((Real.pi / 2) ^ 2 + 1) < 0.289 := by rw [div_lt_iff₀ hd]; nlinarith
    linarith
  · have : 0.288 < 0.5 * 2 / ((Real.pi / 2) ^ 2 + 1) := by rw [lt_div_iff₀ hd]; nlinarith
    linarith

end WikiPhysics.MatsubaraGreen
