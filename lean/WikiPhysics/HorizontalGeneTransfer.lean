import Mathlib

/-!
# Horizontal gene transfer — העברה גנטית אופקית

A mass-action model of plasmid spread, dP/dt = γ P (N − P), and its arithmetic.

* `ratio_grows`: y = P/(N − P) satisfies y' = γ N y; `ratio_with_cost`: with a cost s the rate is γN − s, positive iff N > s/γ.
* `exponential_solution`; `overnight`: ln 10⁶ = 6(ln 2 + ln 5) = 13.8 (the decimal is not proved).
* `conjugation_speed`, `gc_excess`: numbers.

No experimental axiom: γ, s and the G+C contents are illustrative numbers, not measurements quoted with an error bar. The mass-action form was tested by Levin, Stewart and Rice
(Plasmid 2 (1979) 247). **Not checked:** any biological statement.
-/

namespace WikiPhysics.HorizontalGeneTransfer

noncomputable section

theorem ratio_grows (P : ℝ → ℝ) (N g t : ℝ) (h0 : N - P t ≠ 0) (h : HasDerivAt P (g * P t * (N - P t)) t) :
    HasDerivAt (fun s => P s / (N - P s)) (g * N * (P t / (N - P t))) t := by
  have h1 : HasDerivAt (fun s => N - P s) (-(g * P t * (N - P t))) t := h.const_sub N
  have h2 := h.div h1 h0
  convert h2 using 1
  generalize P t = p at h0 ⊢
  first | (field_simp; done) | (field_simp; ring1)

theorem exponential_solution (y0 r t : ℝ) : HasDerivAt (fun s : ℝ => y0 * Real.exp (r * s)) (r * (y0 * Real.exp (r * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => r * s) r t := by
    have h2 := (hasDerivAt_id' t).const_mul r
    convert h2 using 1
    ring
  have h3 := h1.exp.const_mul y0
  convert h3 using 1
  ring

theorem ratio_with_cost (g N s : ℝ) (hg : 0 < g) : 0 < g * N - s ↔ s / g < N := by
  rw [div_lt_iff₀ hg]
  constructor <;> intro h <;> linarith

theorem threshold_example : (0.05 / 1e-9 : ℝ) = 5e7 := by norm_num

theorem overnight : Real.log 1e6 = 6 * (Real.log 2 + Real.log 5) := by
  rw [← Real.log_mul (by norm_num) (by norm_num), show (1e6 : ℝ) = (2 * 5) ^ 6 by norm_num, Real.log_pow]
  norm_num

theorem conjugation_speed : (770 : ℝ) < 4.64e6 / 6000 ∧ (1e5 / (4.64e6 / 6000) : ℝ) < 180 := by constructor <;> norm_num

/-- eight standard deviations -/
theorem gc_excess : (8 : ℝ) ^ 2 * (0.51 * 0.49 / 1000) < 0.13 ^ 2 := by norm_num

end

end WikiPhysics.HorizontalGeneTransfer
