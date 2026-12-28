import WikiPhysics.Basic

/-!
# Geometrical optics — אופטיקה גאומטרית

* No experimental axiom: refractive indices enter as given numbers.
* `leg_time`: d/dx √(a²+x²)/v = x/(v√(a²+x²)), i.e. sin θ/v, the step that turns Fermat's principle into Snell's law.
* `lens_matrix`, `image_condition`: the product of the three ray matrices, and that its upper right entry vanishes
  iff 1/s + 1/s' = 1/f. `telescope`: two lenses at distance f₁ + f₂.
* `mirror_focus`: the law 1/s + 1/s' = 1/f for the make-up mirror. `brewster`: n₁ sin θ = n₂ cos θ iff tan θ = n₂/n₁.
* `lifeguard`: the interior point beats both the straight line and the shortest swim (bounded square roots; swimming 1.5 m/s is written as 2/3 s per metre).
* `corner`: three reflections reverse the direction. `pinhole`: 0.51 < √(2.44 λ L) < 0.52 mm.
* Not proved: the eikonal limit, the ray equation, the spherical aberration limit, the mirage angle.
-/

namespace WikiPhysics.GeometricalOptics

noncomputable section

theorem leg_time (a v x : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun s => Real.sqrt (a ^ 2 + s ^ 2) / v) (x / Real.sqrt (a ^ 2 + x ^ 2) / v) x := by
  have hp : a ^ 2 + x ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => a ^ 2 + s ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (a ^ 2)
  have h2 := (h1.sqrt hp).div_const v
  have e : x / Real.sqrt (a ^ 2 + x ^ 2) / v = 2 * x / (2 * Real.sqrt (a ^ 2 + x ^ 2)) / v := by
    rw [mul_div_mul_left _ _ (two_ne_zero)]
  rw [e]; exact h2

theorem lens_matrix (s t f : ℝ) :
    !![1, t; 0, 1] * !![1, 0; -(1 / f), 1] * !![1, s; 0, 1] =
      !![1 - t * (1 / f), s + t - s * t * (1 / f); -(1 / f), 1 - s * (1 / f)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem image_condition (s t f : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    s + t - s * t * (1 / f) = 0 ↔ 1 / s + 1 / t = 1 / f := by
  have hst : s * t ≠ 0 := mul_ne_zero hs ht
  have e : 1 / s + 1 / t = (s + t) / (s * t) := by
    rw [div_add_div _ _ hs ht]; congr 1; ring
  rw [e, div_eq_iff hst]
  constructor <;> intro h <;> linarith

theorem telescope (f1 f2 : ℝ) (h1 : f1 ≠ 0) (h2 : f2 ≠ 0) :
    -(1 / f2) * (1 - (f1 + f2) * (1 / f1)) - 1 / f1 = 0 ∧ 1 - (f1 + f2) * (1 / f1) = -(f2 / f1) ∧
    1 - (f1 + f2) * (1 / f2) = -(f1 / f2) := by
  refine ⟨?_, ?_, ?_⟩ <;> first | (field_simp; ring) | field_simp

theorem mirror_focus : (1 : ℝ) / 0.3 + 1 / (-0.75) = 1 / 0.5 ∧ -((-0.75 : ℝ) / 0.3) = 2.5 := by
  constructor <;> norm_num

theorem lens_table : (1 : ℝ) / 50 + 1 / 12.5 = 1 / 10 ∧ (1 : ℝ) / 15 + 1 / 30 = 1 / 10 ∧
    (1 : ℝ) / 5 + 1 / (-10) = 1 / 10 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem brewster (n1 n2 t : ℝ) (h1 : n1 ≠ 0) (hc : Real.cos t ≠ 0) :
    n1 * Real.sin t = n2 * Real.cos t ↔ Real.tan t = n2 / n1 := by
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc h1]
  constructor <;> intro h <;> linarith

theorem lifeguard :
    Real.sqrt (30 ^ 2 + 36.64 ^ 2) / 7 + Real.sqrt (20 ^ 2 + 3.36 ^ 2) * (2 / 3) < 20.3 ∧
    (20.4 : ℝ) < 50 / 7 + 20 * (2 / 3) ∧ (22.5 : ℝ) < Real.sqrt (30 ^ 2 + 24 ^ 2) / 7 + Real.sqrt (20 ^ 2 + 16 ^ 2) * (2 / 3) := by
  have a1 : Real.sqrt (30 ^ 2 + 36.64 ^ 2) < 47.37 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a2 : Real.sqrt (20 ^ 2 + 3.36 ^ 2) < 20.29 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a3 : 38.41 < Real.sqrt (30 ^ 2 + 24 ^ 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a4 : 25.61 < Real.sqrt (20 ^ 2 + 16 ^ 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · clear a3 a4
    generalize Real.sqrt (30 ^ 2 + 36.64 ^ 2) = p at a1 ⊢
    generalize Real.sqrt (20 ^ 2 + 3.36 ^ 2) = q at a2 ⊢
    linarith
  · norm_num
  · clear a1 a2
    generalize Real.sqrt (30 ^ 2 + 24 ^ 2) = p at a3 ⊢
    generalize Real.sqrt (20 ^ 2 + 16 ^ 2) = q at a4 ⊢
    linarith

theorem corner (x y z : ℝ) :
    (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, -p.2.2)) ((fun p : ℝ × ℝ × ℝ => (p.1, -p.2.1, p.2.2)) (-x, y, z)) =
      (-x, -y, -z) := rfl

theorem pinhole : (0.51e-3 : ℝ) ^ 2 < 2.44 * 550e-9 * 0.2 ∧ 2.44 * 550e-9 * 0.2 < (0.52e-3 : ℝ) ^ 2 := by
  constructor <;> norm_num

end

end WikiPhysics.GeometricalOptics
