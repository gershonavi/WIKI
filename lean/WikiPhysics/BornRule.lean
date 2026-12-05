import WikiPhysics.Basic

/-!
# כלל בורן — worked examples

* spin ½ prepared along one axis and measured along another at angle θ:
  `P(±) = cos²(θ/2), sin²(θ/2)`, they sum to 1, and `⟨σ⟩ = cos θ`;
* a rotation (unitary evolution) preserves the total probability;
* interference: `|1 + e^{iφ}|² = 2 + 2 cos φ`, not 2;
* particle in a box, ground state: `P(0 < x < L/4) = 1/4 − 1/(2π) ≈ 0.0908` (with an actual integral);
* the trine POVM: three elements `(2/3)|φₖ⟩⟨φₖ|` that sum to the identity.
-/

namespace WikiPhysics.BornRule
open WikiPhysics

/-- Spin ½: the two Born probabilities sum to one. -/
theorem spin_total (θ : ℝ) : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq (θ / 2)

/-- Expectation value: `(+1)·cos²(θ/2) + (−1)·sin²(θ/2) = cos θ`. -/
theorem spin_expectation (θ : ℝ) :
    1 * Real.cos (θ / 2) ^ 2 + (-1) * Real.sin (θ / 2) ^ 2 = Real.cos θ := by
  have h : θ = 2 * (θ / 2) := by ring
  conv_rhs => rw [h, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

/-- A real rotation by `t` (the simplest unitary) keeps `a² + b²`. -/
theorem rotation_preserves (a b t : ℝ) :
    (Real.cos t * a - Real.sin t * b) ^ 2 + (Real.sin t * a + Real.cos t * b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h := Real.sin_sq_add_cos_sq t
  linear_combination (a ^ 2 + b ^ 2) * h

/-- Two paths with relative phase φ: `|1 + e^{iφ}|² = (1 + cos φ)² + sin² φ = 2 + 2 cos φ`. -/
theorem interference (φ : ℝ) :
    (1 + Real.cos φ) ^ 2 + Real.sin φ ^ 2 = 2 + 2 * Real.cos φ := by
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination h

/-- Particle in a box of width L, ground state `ψ = √(2/L) sin(πx/L)`. Substituting `u = πx/L`,
the probability of `0 < x < L/4` is `(2/π) ∫₀^{π/4} sin² u du = 1/4 − 1/(2π)`. -/
theorem box_probability :
    2 / Real.pi * ∫ u in (0 : ℝ)..(Real.pi / 4), Real.sin u ^ 2 = 1 / 4 - 1 / (2 * Real.pi) := by
  rw [integral_sin_sq]
  rw [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hh : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, h2]; norm_num
  rw [hh]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

theorem box_value : 0.0908 < 1 / 4 - 1 / (2 * Real.pi) ∧ 1 / 4 - 1 / (2 * Real.pi) < 0.0909 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < 2 * Real.pi := by positivity
  have e1 : 1 / (2 * Real.pi) < 1 / (2 * 3.1415) := by
    apply one_div_lt_one_div_of_lt (by norm_num); linarith
  have e2 : 1 / (2 * 3.1416) < 1 / (2 * Real.pi) := by
    apply one_div_lt_one_div_of_lt hpos; linarith
  constructor
  · have : (1 : ℝ) / (2 * 3.1415) < 0.1592 := by norm_num
    linarith
  · have : (0.1591 : ℝ) < 1 / (2 * 3.1416) := by norm_num
    linarith

/-- Trine POVM: `φ₁ = (1, 0)`, `φ₂ = (−1/2, √3/2)`, `φ₃ = (−1/2, −√3/2)`, each weighted 2/3.
The xx, yy and xy entries of `Σ (2/3) φφᵀ` are 1, 1 and 0. -/
theorem trine :
    2 / 3 * (1 * 1 + (-1 / 2) * (-1 / 2) + (-1 / 2) * (-1 / 2) : ℝ) = 1 ∧
    2 / 3 * (0 * 0 + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) + (-(Real.sqrt 3 / 2)) * (-(Real.sqrt 3 / 2))) = 1 ∧
    2 / 3 * (1 * 0 + (-1 / 2) * (Real.sqrt 3 / 2) + (-1 / 2) * (-(Real.sqrt 3 / 2))) = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by norm_num, ?_, by ring⟩
  linear_combination (1 / 3) * h3

end WikiPhysics.BornRule
