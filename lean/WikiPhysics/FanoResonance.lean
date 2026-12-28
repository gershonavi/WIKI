import Mathlib

/-!
# Fano resonance — תהודת פאנו

* `amplitude`: 1 + (q − i)/(ε + i) = (ε + q)/(ε + i) over the complex numbers.
* `fano_zero`, `fano_peak`: σ(−q) = 0 and σ(1/q) = 1 + q².
* `fano_bound`: σ(ε) ≤ 1 + q² for every ε, so the value at 1/q is the maximum.
* `at_resonance`, `window`: σ(0) = q², and q = 0 gives ε²/(1+ε²).
* `mechanical_zero`: the driven oscillator stands still at ω = ω₂.
* `helium_zero_above_resonance`: with the measured q the zero lies above the resonance energy, 60.15 eV.
* `helium_peak_height`: the peak is 8.0 to 9.2 times the background.
* `not_window`: a symmetric dip, q = 0, is excluded.

Experimental axiom: q = −2.75 for the helium 2s2p resonance, from memory. The bar ±0.10 is ours:
published values scatter within it. E₀ = 60.15 eV and Γ = 0.037 eV are rounded inputs.
-/

namespace WikiPhysics.FanoResonance

noncomputable section

theorem amplitude (e q : ℝ) :
    (1 : ℂ) + ((q : ℂ) - Complex.I) / ((e : ℂ) + Complex.I) = ((e : ℂ) + q) / ((e : ℂ) + Complex.I) := by
  have h : (e : ℂ) + Complex.I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
  rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
  ring

def sigma (q e : ℝ) : ℝ := (e + q) ^ 2 / (e ^ 2 + 1)

theorem fano_zero (q : ℝ) : sigma q (-q) = 0 := by unfold sigma; simp

theorem fano_bound (q e : ℝ) : sigma q e ≤ 1 + q ^ 2 := by
  unfold sigma
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (e * q - 1)]

theorem fano_peak (q : ℝ) (hq : q ≠ 0) : sigma q (1 / q) = 1 + q ^ 2 := by
  unfold sigma
  rw [div_eq_iff (by positivity)]
  first | (field_simp; ring) | field_simp

theorem at_resonance (q : ℝ) : sigma q 0 = q ^ 2 := by unfold sigma; norm_num

theorem window (e : ℝ) : sigma 0 e = e ^ 2 / (e ^ 2 + 1) := by unfold sigma; rw [add_zero]

theorem example_two : sigma 2 (1 / 2) = 5 ∧ sigma 2 (-2) = 0 := by
  unfold sigma; constructor <;> norm_num

/-- a = ω₁² − ω², b = ω₂² − ω²; when b = 0 the driven mass does not move -/
theorem mechanical_zero (a k F x1 x2 : ℝ) (hk : k ≠ 0) (h1 : a * x1 + k * x2 = F)
    (h2 : 0 * x2 + k * x1 = 0) : x1 = 0 ∧ k * x2 = F := by
  have h3 : k * x1 = 0 := by linarith
  have h4 : x1 = 0 := (mul_eq_zero.mp h3).resolve_left hk
  refine ⟨h4, ?_⟩
  rw [h4] at h1; linarith

axiom qHe : ℝ
/-- helium 2s2p: q = −2.75, our bar 0.10 -/
axiom qHe_bar : |qHe - (-2.75)| ≤ 0.10

/-- the zero sits at ε = −q, i.e. at 60.15 + 0.0185·(−q) eV -/
theorem helium_zero_above_resonance :
    (60.198 : ℝ) < 60.15 + 0.0185 * (-qHe) ∧ 60.15 + 0.0185 * (-qHe) < (60.204 : ℝ) := by
  have b := abs_le.mp qHe_bar
  constructor <;> linarith [b.1, b.2]

theorem helium_peak_height : (8.0 : ℝ) < 1 + qHe ^ 2 ∧ 1 + qHe ^ 2 < (9.2 : ℝ) := by
  have b := abs_le.mp qHe_bar
  have l : (-2.85 : ℝ) ≤ qHe := by linarith [b.1]
  have u : qHe ≤ (-2.65 : ℝ) := by linarith [b.2]
  constructor <;> nlinarith

theorem not_window : qHe ≠ 0 := by
  have b := (abs_le.mp qHe_bar).2
  intro h; rw [h] at b; norm_num at b

end

end WikiPhysics.FanoResonance
