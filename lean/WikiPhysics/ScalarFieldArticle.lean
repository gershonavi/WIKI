import Mathlib

/-!
# Scalar field — שדה סקלרי

* `rotated_field`: with x = c(x′ − y′), y = c(x′ + y′), 2c² = 1, the field x² − y² becomes −2x′y′;
  `rotated_value`: at (√2, −√2) it is 4.
* `hill_height`, `hill_gradient_x`, `hill_gradient_y`, `hill_level`: the hill h = 1000 − 0.01x² − 0.04y² at
  (50, 25): height 950, partial derivatives −1 and −2, and (2, −1) is orthogonal to the gradient.
* `neighbours_quadratic`: for a quadratic, the mean of the two neighbours minus the value is exactly (h²/2)·f″.
* `one_over_r`: d(1/r)/dr = −1/r².
* `higgs_minimum`: −μ²x + λx² ≥ −μ⁴/4λ with x = φ², and equality at x = μ²/2λ.
* `klein_gordon`: ħ²ω² = ħ²k²c² + m²c⁴ is E² = p²c² + m²c⁴ with E = ħω, p = ħk.
* `pion_range`: 197.3/140 is between 1.40 and 1.41 fm.
No experimental axiom: the examples are mathematical, the pion mass is entered as a rounded number.
-/

namespace WikiPhysics.ScalarFieldArticle

noncomputable section

theorem rotated_field (c x y : ℝ) (hc : 2 * c ^ 2 = 1) :
    (c * (x - y)) ^ 2 - (c * (x + y)) ^ 2 = -2 * x * y := by
  linear_combination (-2 * x * y) * hc

theorem rotated_value : -2 * Real.sqrt 2 * (-Real.sqrt 2) = 4 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

def hill (x y : ℝ) : ℝ := 1000 - 0.01 * x ^ 2 - 0.04 * y ^ 2

theorem hill_height : hill 50 25 = 950 := by unfold hill; norm_num

theorem hill_gradient_x : HasDerivAt (fun x => hill x 25) (-1) 50 := by
  unfold hill
  have h := (((hasDerivAt_pow 2 (50 : ℝ)).const_mul 0.01).const_sub 1000).sub_const (0.04 * (25 : ℝ) ^ 2)
  convert h using 1; norm_num

theorem hill_gradient_y : HasDerivAt (fun y => hill 50 y) (-2) 25 := by
  unfold hill
  have h := ((hasDerivAt_pow 2 (25 : ℝ)).const_mul 0.04).const_sub (1000 - 0.01 * (50 : ℝ) ^ 2)
  convert h using 1; norm_num

theorem hill_level : (-1 : ℝ) * 2 + (-2) * (-1) = 0 ∧ (-1 : ℝ) ^ 2 + (-2) ^ 2 = 5 := by
  constructor <;> norm_num

theorem neighbours_quadratic (a b c x h : ℝ) :
    ((a * (x + h) ^ 2 + b * (x + h) + c) + (a * (x - h) ^ 2 + b * (x - h) + c)) / 2
      - (a * x ^ 2 + b * x + c) = h ^ 2 / 2 * (2 * a) := by ring

theorem one_over_r (r : ℝ) (hr : r ≠ 0) : HasDerivAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) r :=
  hasDerivAt_inv hr

theorem higgs_minimum (m l x : ℝ) (hl : 0 < l) :
    -(m ^ 4) / (4 * l) ≤ -m ^ 2 * x + l * x ^ 2 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (2 * l * x - m ^ 2)]

theorem higgs_at_minimum (m l x : ℝ) (h : 2 * l * x = m ^ 2) :
    (-m ^ 2 * x + l * x ^ 2) * (4 * l) = -(m ^ 4) := by
  have e : (-m ^ 2 * x + l * x ^ 2) * (4 * l) = -2 * m ^ 2 * (2 * l * x) + (2 * l * x) ^ 2 := by ring
  rw [e, h]; ring

theorem klein_gordon (hb w k m c E p : ℝ) (hE : E = hb * w) (hp : p = hb * k)
    (h : hb ^ 2 * w ^ 2 = hb ^ 2 * k ^ 2 * c ^ 2 + m ^ 2 * c ^ 4) :
    E ^ 2 = p ^ 2 * c ^ 2 + (m * c ^ 2) ^ 2 := by
  rw [hE, hp]; linear_combination h

theorem pion_range : (1.40 : ℝ) < 197.3 / 140 ∧ 197.3 / 140 < (1.41 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.ScalarFieldArticle
