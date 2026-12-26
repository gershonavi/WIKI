import WikiPhysics.Basic

/-!
# Three-moment equation (משוואת שלושת המומנטים)

**No experimental axiom.** The equation is an exact consequence of Euler–Bernoulli beam
theory; the article's examples are design calculations. Proved here:
* slope continuity over a support, with the simply-supported end rotations
  `θ_B = L₁(M₀ + 2M₁)/(6EI) + w₁L₁³/(24EI)` and
  `θ_A = −L₂(2M₁ + M₂)/(6EI) − w₂L₂³/(24EI)`, is equivalent to Clapeyron's equation
  `M₀L₁ + 2M₁(L₁ + L₂) + M₂L₂ = −(w₁L₁³ + w₂L₂³)/4`;
* two equal spans: `M₁ = −wL²/8`; three equal spans: `M₁ = M₂ = −wL²/10`;
* the numbers of the examples (reactions 15 + 50 + 15 = 80 kN, span moment 11.25 kN m,
  unequal spans M₁ = −35 kN m);
* the decay ratio of end effects in a long beam, `r = −2 + √3`, solves `r² + 4r + 1 = 0`.
-/

namespace WikiPhysics.ThreeMomentEquation

theorem clapeyron (EI L1 L2 M0 M1 M2 w1 w2 : ℝ) (hEI : EI ≠ 0)
    (hcont : L1 / (6 * EI) * (M0 + 2 * M1) + w1 * L1 ^ 3 / (24 * EI)
      = -(L2 / (6 * EI) * (2 * M1 + M2)) - w2 * L2 ^ 3 / (24 * EI)) :
    M0 * L1 + 2 * M1 * (L1 + L2) + M2 * L2 = -(w1 * L1 ^ 3 + w2 * L2 ^ 3) / 4 := by
  have h : EI * EI⁻¹ = 1 := mul_inv_cancel₀ hEI
  linear_combination (6 * EI) * hcont
    - (L1 * (M0 + 2 * M1) + L2 * (2 * M1 + M2) + (w1 * L1 ^ 3 + w2 * L2 ^ 3) / 4) * h

theorem two_equal_spans (w L M1 : ℝ) (hL : L ≠ 0)
    (h : 2 * M1 * (L + L) = -(w * L ^ 3 + w * L ^ 3) / 4) : M1 = -(w * L ^ 2) / 8 := by
  have h4 : M1 * L = -(w * L ^ 2) / 8 * L := by linear_combination h / 4
  exact mul_right_cancel₀ hL h4

theorem three_equal_spans (w L M1 M2 : ℝ) (hL : L ≠ 0)
    (h1 : 4 * L * M1 + L * M2 = -(w * L ^ 3) / 2)
    (h2 : L * M1 + 4 * L * M2 = -(w * L ^ 3) / 2) :
    M1 = -(w * L ^ 2) / 10 ∧ M2 = -(w * L ^ 2) / 10 := by
  have e1 : L * (5 * M1 + w * L ^ 2 / 2) = 0 := by linear_combination (4 * h1 - h2) / 3
  have e2 : L * (5 * M2 + w * L ^ 2 / 2) = 0 := by linear_combination (4 * h2 - h1) / 3
  rcases mul_eq_zero.mp e1 with h | h
  · exact absurd h hL
  rcases mul_eq_zero.mp e2 with k | k
  · exact absurd k hL
  constructor <;> linarith

theorem example_numbers :
    (10:ℝ) * 4 / 2 + (-20) / 4 = 15 ∧ (15:ℝ) + 50 + 15 = 10 * 8 ∧
    (15:ℝ) * 1.5 - 10 * 1.5 ^ 2 / 2 = 11.25 ∧ (-700:ℝ) / (2 * 10) = -35 ∧
    -(10 * 4 ^ 3 + 10 * 6 ^ 3 : ℝ) / 4 = -700 := by
  norm_num

theorem decay_root : (-2 + Real.sqrt 3) ^ 2 + 4 * (-2 + Real.sqrt 3) + 1 = 0 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination h

end WikiPhysics.ThreeMomentEquation
