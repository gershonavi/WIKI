import WikiPhysics.Basic

/-!
# CHSH inequality (אי-שוויון CHSH)

**Experimental axiom:** Aspect, Grangier and Roger (1982), two-channel polarisers:
`S_exp = 2.697 ± 0.015` (published statistical error).
* `qm_within_error_bar`: their quantum-mechanical prediction for the actual apparatus,
  `2.70` (quoted from the paper, which includes polariser and aperture imperfections), lies
  inside the bar;
* `local_outside_error_bar`: the local-realist bound `2` lies far outside;
* `ideal_outside_error_bar`: the ideal value `2√2 ≈ 2.828` also lies outside — the
  measured value is reduced by the imperfections.

Exact checks:
* `local_bound`: for any outcomes/averages `a, a', b, b' ∈ [−1, 1]`,
  `|a b − a b' + a' b + a' b'| ≤ 2` (the CHSH inequality for one hidden-variable value;
  averaging preserves it);
* `quantum_value`: with `E(θ) = cos θ` and the Bell-test angles, `S = 3 cos(π/4) − cos(3π/4)
  = 2√2`;
* `vector_bound`: for unit vectors the correlations are inner products, and
  `|b − b'| + |b + b'| = √(2−2c) + √(2+2c) ≤ 2√2` (Tsirelson-type bound);
* `game_values`: CHSH game — classical `3/4`, quantum `(2+√2)/4 ∈ (0.853, 0.854)`.
-/

namespace WikiPhysics.CHSHInequality

open WikiPhysics

theorem local_bound (a a' b b' : ℝ) (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hb : |b| ≤ 1) (hb' : |b'| ≤ 1) :
    |a * b - a * b' + a' * b + a' * b'| ≤ 2 := by
  have e : a * b - a * b' + a' * b + a' * b' = a * (b - b') + a' * (b + b') := by ring
  rw [e]
  have h1 : |a * (b - b')| ≤ |b - b'| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha
  have h2 : |a' * (b + b')| ≤ |b + b'| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha'
  have h3 : |b - b'| + |b + b'| ≤ 2 := by
    obtain ⟨hb1, hb2⟩ := abs_le.mp hb
    obtain ⟨hc1, hc2⟩ := abs_le.mp hb'
    rcases abs_cases (b - b') with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (b + b') with ⟨k, _⟩ | ⟨k, _⟩ <;> linarith
  calc |a * (b - b') + a' * (b + b')| ≤ |a * (b - b')| + |a' * (b + b')| := abs_add_le _ _
    _ ≤ |b - b'| + |b + b'| := add_le_add h1 h2
    _ ≤ 2 := h3

theorem quantum_value :
    3 * Real.cos (Real.pi / 4) - Real.cos (3 * Real.pi / 4) = 2 * Real.sqrt 2 := by
  have h1 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  rw [h1, Real.cos_pi_div_four]; ring

theorem vector_bound (c : ℝ) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    Real.sqrt (2 - 2 * c) + Real.sqrt (2 + 2 * c) ≤ 2 * Real.sqrt 2 := by
  have hx := Real.sq_sqrt (show (0:ℝ) ≤ 2 - 2 * c by linarith)
  have hy := Real.sq_sqrt (show (0:ℝ) ≤ 2 + 2 * c by linarith)
  have hx0 := Real.sqrt_nonneg (2 - 2 * c)
  have hy0 := Real.sqrt_nonneg (2 + 2 * c)
  have h8 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
    rw [show (8:ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h8]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (Real.sqrt (2 - 2 * c) - Real.sqrt (2 + 2 * c))]

theorem game_values :
    (3:ℝ) / 4 = 0.75 ∧ (0.853:ℝ) < (2 + Real.sqrt 2) / 4 ∧ (2 + Real.sqrt 2) / 4 < (0.854:ℝ) := by
  have s1 : (1.414:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < (1.4143:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

axiom Sexp : ℝ
noncomputable def aspectBar : Bar := pm 2.697 0.015
axiom Sexp_bar : aspectBar.mem Sexp

theorem qm_within_error_bar : aspectBar.mem 2.70 := by
  show (2.697:ℝ) - 0.015 ≤ 2.70 ∧ (2.70:ℝ) ≤ 2.697 + 0.015
  constructor <;> norm_num

theorem local_outside_error_bar : (2:ℝ) < aspectBar.lo := by
  show (2:ℝ) < 2.697 - 0.015; norm_num

theorem ideal_outside_error_bar : aspectBar.hi < 2 * Real.sqrt 2 := by
  have s1 : (1.414:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  show (2.697:ℝ) + 0.015 < 2 * Real.sqrt 2
  linarith

end WikiPhysics.CHSHInequality
