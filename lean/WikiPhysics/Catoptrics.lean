import WikiPhysics.Basic

/-!
# Catoptrics (קטופטריקה)

**No experimental axiom**: the article's results are geometric theorems of reflection.

Checks:
* `hero_shortest`: for any reflection point, the broken path is at least the straight
  distance to the mirror image, `√((p+r)² + (q+s)²) ≤ √(p²+q²) + √(r²+s²)` (Minkowski in
  the plane; Hero of Alexandria's argument);
* `hero_equal_angles`: at `x* = ad/(a+b)` the tangents of the angles of incidence and
  reflection are equal, `x*/a = (d − x*)/b`;
* `hero_example`: `a = 1`, `b = 2`, `d = 3`: the minimum path is `√18 = 3√2`;
* `parabola_focus`: every point of `y = x²/(4f)` is as far from the focus `(0,f)` as from
  the directrix `y = −f` — the reason a paraboloid has no spherical aberration;
* `mirror_equation_example`: `R = 0.4 m`, `s = 0.6 m`: `s' = 0.3 m` satisfies
  `1/s + 1/s' = 2/R`;
* `spherical_aberration_example`: for `R = 1`, `h = 0.2`, `cos θ = √0.96 ∈ (0.9797, 0.9798)`
  and the marginal focus `R(1 − 1/(2cos θ)) ∈ (0.4896, 0.4898)`, about 10 mm short of `R/2`.
-/

namespace WikiPhysics.Catoptrics

theorem hero_shortest (p q r s : ℝ) :
    Real.sqrt ((p + r) ^ 2 + (q + s) ^ 2) ≤ Real.sqrt (p ^ 2 + q ^ 2) + Real.sqrt (r ^ 2 + s ^ 2) := by
  have hA : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  have hB : 0 ≤ r ^ 2 + s ^ 2 := by positivity
  have sA := Real.sq_sqrt hA
  have sB := Real.sq_sqrt hB
  have cs : (p * r + q * s) ^ 2 ≤ (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) := by
    nlinarith [sq_nonneg (p * s - q * r)]
  have h1 : p * r + q * s ≤ Real.sqrt (p ^ 2 + q ^ 2) * Real.sqrt (r ^ 2 + s ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt cs)
  have hsum : 0 ≤ Real.sqrt (p ^ 2 + q ^ 2) + Real.sqrt (r ^ 2 + s ^ 2) := by positivity
  rw [← Real.sqrt_sq hsum]
  apply Real.sqrt_le_sqrt
  nlinarith

theorem hero_equal_angles (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a * d / (a + b)) / a = (d - a * d / (a + b)) / b := by
  have hab : a + b ≠ 0 := by linarith
  field_simp
  ring

theorem hero_example : Real.sqrt ((1:ℝ) ^ 2 + 1 ^ 2) + Real.sqrt ((2:ℝ) ^ 2 + 2 ^ 2) = Real.sqrt 18 := by
  have h1 : Real.sqrt ((2:ℝ) ^ 2 + 2 ^ 2) = 2 * Real.sqrt ((1:ℝ) ^ 2 + 1 ^ 2) := by
    rw [show (2:ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 * (1 ^ 2 + 1 ^ 2) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 18 = 3 * Real.sqrt ((1:ℝ) ^ 2 + 1 ^ 2) := by
    rw [show (18:ℝ) = 3 ^ 2 * (1 ^ 2 + 1 ^ 2) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h1, h2]; ring

theorem parabola_focus (x f : ℝ) (hf : f ≠ 0) :
    x ^ 2 + (x ^ 2 / (4 * f) - f) ^ 2 = (x ^ 2 / (4 * f) + f) ^ 2 := by
  field_simp
  ring

theorem mirror_equation_example : 1 / (0.6:ℝ) + 1 / 0.3 = 2 / 0.4 := by norm_num

theorem spherical_aberration_example :
    (0.9797:ℝ) < Real.sqrt 0.96 ∧ Real.sqrt 0.96 < 0.9798 ∧
      (0.4896:ℝ) < 1 - 1 / (2 * Real.sqrt 0.96) ∧ 1 - 1 / (2 * Real.sqrt 0.96) < 0.4898 := by
  have h1 : (0.9797:ℝ) < Real.sqrt 0.96 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 0.96 < (0.9798:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < 2 * Real.sqrt 0.96 := by linarith
  refine ⟨h1, h2, ?_, ?_⟩
  · have : 1 / (2 * Real.sqrt 0.96) < 0.5104 := by rw [div_lt_iff₀ hp]; nlinarith
    linarith
  · have : (0.5102:ℝ) < 1 / (2 * Real.sqrt 0.96) := by rw [lt_div_iff₀ hp]; nlinarith
    linarith

end WikiPhysics.Catoptrics
