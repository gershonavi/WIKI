import WikiPhysics.Basic

/-!
# Demagnetizing factor (מקדם דה-מגנטיזציה)

**No experimental axiom**: magnetostatics of uniformly magnetized bodies.

* `sphere_third`: equal factors with sum 1 are 1/3 each;
* `apparent_susceptibility`: `M = χ(H₀ − N M)` ⟹ `M = χ/(1 + Nχ)·H₀` (for `1 + Nχ ≠ 0`);
* `ferrite_examples`: `1000/(1 + 0.01·1000) ∈ (90.9, 91.0)`, sphere `∈ (2.99, 3.0)`;
* `superconducting_sphere`: `χ = −1`, `N = 1/3` ⟹ `χ_eff = −3/2`;
* `equator_field`: outside field at the equator `1 − (1/2)(3·0 − 1) = 3/2` (units `B₀`);
* `kittel_film`: `0.1·(0.1 + 2.15) = 0.225` and `28·√0.225 ∈ (13.2, 13.4)` GHz.
-/

namespace WikiPhysics.DemagnetizingFactor

theorem sphere_third (N : ℝ) (h : N + N + N = 1) : N = 1 / 3 := by linarith

theorem apparent_susceptibility (χ N H0 M : ℝ) (hne : 1 + N * χ ≠ 0)
    (h : M = χ * (H0 - N * M)) : M = χ / (1 + N * χ) * H0 := by
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  linarith [h]

theorem ferrite_examples :
    (90.9 : ℝ) < 1000 / (1 + 0.01 * 1000) ∧ (1000 / (1 + 0.01 * 1000) : ℝ) < 91.0 ∧
    (2.99 : ℝ) < 1000 / (1 + 1 / 3 * 1000) ∧ (1000 / (1 + 1 / 3 * 1000) : ℝ) < 3.0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem superconducting_sphere : (-1 : ℝ) / (1 + 1 / 3 * (-1)) = -3 / 2 := by norm_num

theorem equator_field : (1 : ℝ) - 1 / 2 * (3 * 0 - 1) = 3 / 2 := by norm_num

theorem kittel_film :
    (0.1 : ℝ) * (0.1 + 2.15) = 0.225 ∧ 13.2 < 28 * Real.sqrt 0.225 ∧ 28 * Real.sqrt 0.225 < 13.4 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have : (0.4714 : ℝ) < Real.sqrt 0.225 := by
      rw [show (0.4714 : ℝ) = Real.sqrt (0.4714 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · have : Real.sqrt 0.225 < (0.4744 : ℝ) := by
      rw [show (0.4744 : ℝ) = Real.sqrt (0.4744 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end WikiPhysics.DemagnetizingFactor
