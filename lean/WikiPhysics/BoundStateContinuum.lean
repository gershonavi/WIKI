import WikiPhysics.Basic

/-!
# Bound state in the continuum (מצב קשור ברצף)

**No experimental axiom**: the measured photonic quality factors (up to about
10⁶) are limited by absorption, scattering and finite size, not by a quantity
that the ideal theory predicts with an error bar.

Checks:
* `s_hasDerivAt`: the von Neumann–Wigner variable
  `s(r) = r/2 − sin(2kr)/(4k)` has derivative `sin²(kr)` — the step that removes
  the poles of `cot(kr)` from the potential (and gives `ds = sin²(kr) dr` in the
  normalisation integral);
* Friedrich–Wintgen worked example (`E₁ = 0`, `E₂ = 3/2`, `γ₁ = 1`, `γ₂ = 4`, `κ = 1`):
  the BIC condition `κ(γ₁ − γ₂) = √(γ₁γ₂)(E₁ − E₂)` holds, and at `λ = −1/2` the
  determinant of `H_eff − λ` vanishes: real and imaginary parts of
  `(1/2 − i)(2 − 4i) − (1 − 2i)²` are both zero (written out in real arithmetic);
  the other eigenvalue `2 − 5i` follows from the trace;
* `quasi_bic_scaling`: `Q₀/(α/10)² = 100 · Q₀/α²` (ten times smaller asymmetry,
  a hundred times larger radiative Q).
-/

namespace WikiPhysics.BoundStateContinuum

open WikiPhysics

theorem s_hasDerivAt (k r : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun x => x / 2 - Real.sin (2 * k * x) / (4 * k)) (Real.sin (k * r) ^ 2) r := by
  have h1 : HasDerivAt (fun x => Real.sin (2 * k * x)) (Real.cos (2 * k * r) * (2 * k)) r := by
    have h0 : HasDerivAt (fun x => 2 * k * x) (2 * k) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * k)
    exact h0.sin
  have h2 := ((hasDerivAt_id r).div_const 2).sub (h1.div_const (4 * k))
  have h4k : (4 * k) ≠ 0 := mul_ne_zero four_ne_zero hk
  have e1 : Real.cos (2 * k * r) * (2 * k) / (4 * k) = Real.cos (2 * k * r) / 2 := by
    rw [div_eq_div_iff h4k two_ne_zero]; ring
  have e2 : Real.cos (2 * k * r) = 2 * Real.cos (k * r) ^ 2 - 1 := by
    rw [show 2 * k * r = 2 * (k * r) by ring]; exact Real.cos_two_mul _
  have e3 : (1:ℝ) / 2 - Real.cos (2 * k * r) * (2 * k) / (4 * k) = Real.sin (k * r) ^ 2 := by
    rw [e1, e2]; nlinarith [Real.sin_sq_add_cos_sq (k * r)]
  rw [← e3]
  exact h2

/-- Real arithmetic for `(a + bi)(c + di)`: real part `ac − bd`, imaginary `ad + bc`. -/
theorem fw_determinant :
    -- (1/2 − i)(2 − 4i) = −3 − 4i
    ((1/2:ℝ) * 2 - (-1) * (-4) = -3 ∧ (1/2:ℝ) * (-4) + (-1) * 2 = -4) ∧
    -- (1 − 2i)² = −3 − 4i
    ((1:ℝ) * 1 - (-2) * (-2) = -3 ∧ (1:ℝ) * (-2) + (-2) * 1 = -4) := by
  norm_num

theorem fw_condition : (1:ℝ) * (1 - 4) = 2 * (0 - 3 / 2) ∧ Real.sqrt (1 * 4) = 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (1:ℝ) * 4 = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem fw_trace : (0 + 3 / 2 : ℝ) - (-1 / 2) = 2 ∧ (1 + 4 : ℝ) - 0 = 5 := by norm_num

theorem quasi_bic_scaling (Q0 α : ℝ) (hα : α ≠ 0) :
    Q0 / (α / 10) ^ 2 = 100 * (Q0 / α ^ 2) := by
  field_simp
  ring

end WikiPhysics.BoundStateContinuum
