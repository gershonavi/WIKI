import WikiPhysics.Basic

/-!
# Impurity (extrinsic) conduction in semiconductors (הולכה זיהומית במוליכים למחצה)

No experimental axiom. The doping, the mobilities and the band parameters of silicon are input
numbers (textbook values).

Exact checks:
* Matthiessen's rule with idealised power laws: writing `x = T^{3/2}`, the inverse mobility
  `a x + b / x` is never below `2√(ab)`, so the peak mobility is `1/(2√(ab))`;
* with `μ_L(300 K) = 1450` and `μ_I(300 K) = 6000` cm²/(V s) the peak value `√(μ_L μ_I)/2 = √8700000/2`
  lies between 1474 and 1475 cm²/(V s);
* the combined mobility at 300 K, `μ_L μ_I/(μ_L + μ_I)`, lies between 1167 and 1168 cm²/(V s);
* the resistivity of Si:P with `n = 10¹⁶ cm⁻³` and `μ = 1250 cm²/(V s)` lies between
  0.49 and 0.50 Ω cm.
-/

namespace WikiPhysics.ImpurityConduction

open Real

/-- `a x + b/x ≥ 2√(ab)` for positive `a, b, x`. -/
theorem inverse_mobility_ge (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    2 * √(a * b) ≤ a * x + b / x := by
  set s := √(a * b) with hs
  have hsq : s ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have h1 : 0 ≤ a * (a * x ^ 2 - 2 * s * x + b) := by
    nlinarith [sq_nonneg (a * x - s)]
  have h2 : 0 ≤ a * x ^ 2 - 2 * s * x + b := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg ha hneg
    linarith
  have hbx : b / x * x = b := div_mul_cancel₀ b hx.ne'
  have h3 : 0 ≤ (a * x + b / x - 2 * s) * x := by nlinarith
  have h4 : 0 ≤ a * x + b / x - 2 * s := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hx
    linarith
  linarith

theorem peak_mobility :
    (1474 : ℝ) < Real.sqrt 8700000 / 2 ∧ Real.sqrt 8700000 / 2 < (1475 : ℝ) := by
  have hs0 : 0 ≤ Real.sqrt 8700000 := Real.sqrt_nonneg _
  have hs2 : Real.sqrt 8700000 ^ 2 = 8700000 := Real.sq_sqrt (by norm_num)
  have hlo : (2948 : ℝ) < Real.sqrt 8700000 := by
    nlinarith [hs0, hs2]
  have hhi : Real.sqrt 8700000 < (2950 : ℝ) := by
    nlinarith [hs0, hs2]
  constructor
  · linarith
  · linarith

theorem combined_mobility_300K :
    (1167 : ℝ) < 1450 * 6000 / (1450 + 6000) ∧ 1450 * 6000 / (1450 + 6000) < (1168 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem resistivity_SiP :
    (0.49 : ℝ) < 1 / (1.602e-19 * 1e16 * 1250) ∧ 1 / (1.602e-19 * 1e16 * 1250) < (0.50 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.ImpurityConduction
