import WikiPhysics.Basic

/-!
# Barnes–Hut simulation — the monopole error and the operation count (exact, no experiment)

The Barnes–Hut method is an algorithm, so there is no measured value to compare with and the
file has **no experimental axiom**.

Two equal masses at ±a on the x-axis, field point on the axis at distance d, x = a/d < 1.
Exact field (in units G m/d²): (1/(1 − x)² + 1/(1 + x)²); monopole (all mass at the centre): 2.
* `axis_ratio`: exact/monopole = (1 + x²)/(1 − x²)²;
* `axis_error_quarter`: for x = 1/4 (cell width s = 2a, so s/d = ½) the monopole is too small by
  the factor 544/450, i.e. a 20.9 % error;
* `error_at_least_3x2`: for 0 < x < 1 the relative error is at least 3x² (there is no x-linear
  term because the dipole moment about the centre of mass vanishes);
* `pairs_direct`: n = 10⁶ bodies need n(n − 1)/2 = 499 999 500 000 pair forces by direct summation.
-/

namespace WikiPhysics.BarnesHut

theorem axis_ratio (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (1 / (1 - x) ^ 2 + 1 / (1 + x) ^ 2) / 2 = (1 + x ^ 2) / (1 - x ^ 2) ^ 2 := by
  have a : (1 - x) ≠ 0 := by linarith
  have b : (1 + x) ≠ 0 := by linarith
  have c : (1 - x ^ 2) ≠ 0 := by nlinarith
  field_simp
  ring

theorem axis_error_quarter : (1 / (1 - (1 / 4 : ℝ)) ^ 2 + 1 / (1 + 1 / 4) ^ 2) / 2 = 544 / 450 := by
  norm_num

theorem error_at_least_3x2 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    3 * x ^ 2 ≤ (1 + x ^ 2) / (1 - x ^ 2) ^ 2 - 1 := by
  have hpos : 0 < (1 - x ^ 2) ^ 2 := by
    have : 0 < 1 - x ^ 2 := by nlinarith
    positivity
  rw [le_sub_iff_add_le, le_div_iff₀ hpos]
  have key : 1 + x ^ 2 - (3 * x ^ 2 + 1) * (1 - x ^ 2) ^ 2 = x ^ 4 * (5 - 3 * x ^ 2) := by ring
  have hx2 : x ^ 2 < 1 := by nlinarith
  have : 0 ≤ x ^ 4 * (5 - 3 * x ^ 2) := by
    apply mul_nonneg (by positivity); linarith
  linarith

theorem pairs_direct : (10 ^ 6 : ℕ) * (10 ^ 6 - 1) / 2 = 499999500000 := by norm_num

end WikiPhysics.BarnesHut
