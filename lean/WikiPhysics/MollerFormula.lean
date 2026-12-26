import WikiPhysics.Basic

/-!
# Møller formula (נוסחת מלר)

**No experimental axiom**: QED tree-level results are checked algebraically.

* `angle_variables`: `t = −s sin²(θ/2)`, `u = −s cos²(θ/2)` satisfy `s + t + u = 0`;
* `bracket_90`: at `sin² = cos² = 1/2` the bracket is 18;
* `example_cross_section`: `(1/137.036)²/(2e6)·18·197.33² ∈ (1.86e-5, 1.88e-5)` fm²;
* `mott_90`: distinguishable 8, spin-0 bosons 16, spin-½ fermions 4;
* `polarimeter_90`: `A_zz(90°) = −7/9`;
* `polarimeter_asymmetry`: `(7/9)·0.08·0.85 ∈ (0.052, 0.054)`.
-/

namespace WikiPhysics.MollerFormula

theorem angle_variables (s θ : ℝ) :
    s + (-s * Real.sin (θ / 2) ^ 2) + (-s * Real.cos (θ / 2) ^ 2) = 0 := by
  have h := Real.sin_sq_add_cos_sq (θ / 2)
  linear_combination (-s) * h

theorem bracket_90 :
    (1 + (1 / 2 : ℝ) ^ 2) / (1 / 2) ^ 2 + 2 / ((1 / 2) * (1 / 2)) + (1 + (1 / 2 : ℝ) ^ 2) / (1 / 2) ^ 2 = 18 := by
  norm_num

theorem example_cross_section :
    (1.86e-5 : ℝ) < (1 / 137.036) ^ 2 / (2 * 1e6) * 18 * 197.33 ^ 2 ∧
    ((1 / 137.036) ^ 2 / (2 * 1e6) * 18 * 197.33 ^ 2 : ℝ) < 1.88e-5 := by
  norm_num

theorem mott_90 :
    (1 / (1 / 2 : ℝ) ^ 2 + 1 / (1 / 2) ^ 2 = 8) ∧
    (1 / (1 / 2 : ℝ) ^ 2 + 1 / (1 / 2) ^ 2 + 2 / ((1 / 2) * (1 / 2)) = 16) ∧
    (1 / (1 / 2 : ℝ) ^ 2 + 1 / (1 / 2) ^ 2 - 1 / ((1 / 2) * (1 / 2)) = 4) := by
  norm_num

theorem polarimeter_90 :
    -((7 + Real.cos (Real.pi / 2) ^ 2) * Real.sin (Real.pi / 2) ^ 2) / (3 + Real.cos (Real.pi / 2) ^ 2) ^ 2 = -7 / 9 := by
  simp; norm_num

theorem polarimeter_asymmetry : (0.052 : ℝ) < 7 / 9 * 0.08 * 0.85 ∧ (7 / 9 * 0.08 * 0.85 : ℝ) < 0.054 := by
  norm_num

end WikiPhysics.MollerFormula
