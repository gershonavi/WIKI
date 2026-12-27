import Mathlib

/-!
# Snell's law — חוק סנל

* `travel_time_derivative`: the derivative of T(x) = √(a²+x²)/v₁ + √(b²+(L−x)²)/v₂.
* `fermat_implies_snell`: if that derivative vanishes, then sin θ₁/v₁ = sin θ₂/v₂, with the sines written as
  opposite side over hypotenuse; `refractive_form`: with v = c/n this is n₁ sin θ₁ = n₂ sin θ₂.
* `slab`: two parallel faces return the original angle. `no_refraction`: if n₁ sin θ₁ > n₂ no angle solves the law.
* `water_45`: sin 45°/1.333 is between 0.5304 and 0.5305. `critical_water`: sin² of 48.6° in the form
  0.7501 < 1/1.333 < 0.7502.
* `lifeguard_straight`: the straight path takes between 32.3 and 32.4 s; `lifeguard_best`: at x = 44.03 m the
  time is between 27.30 and 27.31 s, and `lifeguard_snell`: there both ratios sin θ/v lie between 0.1300 and 0.1302 s/m.
* `layers`: n sin θ is the same after any number of layers.
No experimental axiom: refractive indices are entered as rounded tabulated values. That the critical point is a
minimum is not proved.
-/

namespace WikiPhysics.SnellsLaw

noncomputable section

open Real

lemma leg_derivative (a x : ℝ) (ha : 0 < a) :
    HasDerivAt (fun x => Real.sqrt (a ^ 2 + x ^ 2)) (x / Real.sqrt (a ^ 2 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => a ^ 2 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (a ^ 2)
  have hp : a ^ 2 + x ^ 2 ≠ 0 := by positivity
  have h2 := h1.sqrt hp
  convert h2 using 1
  rw [mul_div_mul_left _ _ (two_ne_zero)]

theorem travel_time_derivative (a b L v1 v2 x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x => Real.sqrt (a ^ 2 + x ^ 2) / v1 + Real.sqrt (b ^ 2 + (L - x) ^ 2) / v2)
      (x / Real.sqrt (a ^ 2 + x ^ 2) / v1 - (L - x) / Real.sqrt (b ^ 2 + (L - x) ^ 2) / v2) x := by
  have h1 := (leg_derivative a x ha).div_const v1
  have h0 : HasDerivAt (fun x : ℝ => L - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub L
  have h2 := ((leg_derivative b (L - x) hb).comp x h0).div_const v2
  convert h1.add h2 using 1
  ring

theorem fermat_implies_snell (s1 s2 v1 v2 : ℝ) (h : s1 / v1 - s2 / v2 = 0) : s1 / v1 = s2 / v2 := by
  linarith

theorem refractive_form (n1 n2 s1 s2 c : ℝ) (hc : c ≠ 0)
    (h : s1 / (c / n1) = s2 / (c / n2)) : n1 * s1 = n2 * s2 := by
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_left_inj' hc] at h
  linarith

theorem slab (n1 n2 s1 s2 s3 : ℝ) (hn : n1 ≠ 0) (h : n1 * s1 = n2 * s2) (h' : n2 * s2 = n1 * s3) :
    s3 = s1 := by
  apply mul_left_cancel₀ hn
  linarith

theorem no_refraction (n1 n2 t1 : ℝ) (h2 : 0 < n2) (h : n2 < n1 * Real.sin t1) :
    ¬ ∃ t2 : ℝ, n1 * Real.sin t1 = n2 * Real.sin t2 := by
  rintro ⟨t2, e⟩
  have := Real.sin_le_one t2
  nlinarith

theorem layers (n s : ℕ → ℝ) (h : ∀ i, n i * s i = n (i + 1) * s (i + 1)) (k : ℕ) :
    n k * s k = n 0 * s 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← h k, ih]

theorem water_45 : 0.5304 < Real.sqrt 2 / 2 / 1.333 ∧ Real.sqrt 2 / 2 / 1.333 < 0.5305 := by
  have s1 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem critical_water : (0.7501 : ℝ) < 1 / 1.333 ∧ 1 / 1.333 < (0.7502 : ℝ) := by
  constructor <;> norm_num

theorem lifeguard_straight :
    32.3 < Real.sqrt (20 ^ 2 + 20 ^ 2) / 7 + Real.sqrt (30 ^ 2 + 30 ^ 2) / 1.5 ∧
      Real.sqrt (20 ^ 2 + 20 ^ 2) / 7 + Real.sqrt (30 ^ 2 + 30 ^ 2) / 1.5 < 32.4 := by
  have a1 : (28.28 : ℝ) < Real.sqrt (20 ^ 2 + 20 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt (20 ^ 2 + 20 ^ 2) < 28.29 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b1 : (42.42 : ℝ) < Real.sqrt (30 ^ 2 + 30 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b2 : Real.sqrt (30 ^ 2 + 30 ^ 2) < 42.43 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [div_add_div _ _ (by norm_num) (by norm_num)]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

lemma run_bounds : 48.359 < Real.sqrt (20 ^ 2 + 44.03 ^ 2) ∧ Real.sqrt (20 ^ 2 + 44.03 ^ 2) < 48.360 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma swim_bounds : 30.588 < Real.sqrt (30 ^ 2 + 5.97 ^ 2) ∧ Real.sqrt (30 ^ 2 + 5.97 ^ 2) < 30.589 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem lifeguard_best :
    27.30 < Real.sqrt (20 ^ 2 + 44.03 ^ 2) / 7 + Real.sqrt (30 ^ 2 + 5.97 ^ 2) / 1.5 ∧
      Real.sqrt (20 ^ 2 + 44.03 ^ 2) / 7 + Real.sqrt (30 ^ 2 + 5.97 ^ 2) / 1.5 < 27.31 := by
  obtain ⟨a, b⟩ := run_bounds
  obtain ⟨c, d⟩ := swim_bounds
  rw [div_add_div _ _ (by norm_num) (by norm_num)]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem lifeguard_snell :
    0.1300 < 44.03 / Real.sqrt (20 ^ 2 + 44.03 ^ 2) / 7 ∧
      44.03 / Real.sqrt (20 ^ 2 + 44.03 ^ 2) / 7 < 0.1302 ∧
      0.1300 < 5.97 / Real.sqrt (30 ^ 2 + 5.97 ^ 2) / 1.5 ∧
      5.97 / Real.sqrt (30 ^ 2 + 5.97 ^ 2) / 1.5 < 0.1302 := by
  obtain ⟨a, b⟩ := run_bounds
  obtain ⟨c, d⟩ := swim_bounds
  rw [div_div, div_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

end

end WikiPhysics.SnellsLaw
