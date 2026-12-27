import Mathlib

/-!
# Gleason's theorem (משפט גליסון)

**No experimental axiom:** the theorem is mathematical and predicts no measured number.

The full theorem is **not** proved here. What is checked:
* `bell_step`, `bell_lemma`: the core of the elementary proof that no yes/no assignment exists in
  dimension 3. `Z x y z` reads "the direction `(x, y, z)` has the value 0". If `Z` is invariant under
  scaling and closed under sums of orthogonal vectors, holds for the second and third axes and for
  `(1, ε, 0)` with `0 < ε < 1/2`, then it holds for `(1, 0, 0)`. So a direction of value 1
  cannot be closer than `arctan (1/2)` to a direction of value 0;
* `chain_angle`: `tan 22.5° = √2 − 1 < 1/2`, so four steps of 22.5° bridge a right angle
  (`t = √2 − 1` satisfies `2t = 1 − t²`, the equation `tan 45° = 1`);
* `dim_two`, `dim_two_not_born`: `cos² 3θ` is a frame function in the plane, and vanishes at 30°, where
  the only quadratic form with the values 1 and 0 on the axes and range in `[0, 1]` gives `3/4`;
* `legendre_test`: with `P₂(0) = −1/2, P₄(0) = 3/8, P₆(0) = −5/16` the condition `1 + 2 P_l(0) = 0` holds for
  `l = 2` and fails for `l = 4, 6`;
* `reconstruction`: the worked matrix gives 1/2, 3/10, 1/5 on a rotated frame, sum 1;
* `rational_scaling`: an additive function satisfies `f(1/2 · E) = ½ f(E)` (first step for effects).

Not checked: continuity of general frame functions, the expansion in spherical harmonics, the
passage to higher and complex dimensions, and the figure.
-/

namespace WikiPhysics.GleasonTheorem

theorem bell_step (Z : ℝ → ℝ → ℝ → Prop)
    (hs : ∀ c x y z : ℝ, c ≠ 0 → Z x y z → Z (c * x) (c * y) (c * z))
    (ha : ∀ x y z x' y' z' : ℝ, x * x' + y * y' + z * z' = 0 → Z x y z → Z x' y' z' →
      Z (x + x') (y + y') (z + z'))
    (h2 : Z 0 1 0) (h3 : Z 0 0 1) (e g : ℝ) (he : e ≠ 0) (hg : g ≠ 0) (h : Z 1 e 0) :
    Z 1 0 (e / g + g * e) := by
  have a1 : Z 0 0 (e / g) := by
    have := hs (e / g) 0 0 1 (div_ne_zero he hg) h3
    simpa using this
  have a2 : Z 1 e (e / g) := by
    have := ha 1 e 0 0 0 (e / g) (by ring) h a1
    simpa using this
  have b1 : Z 0 (-e) 0 := by
    have := hs (-e) 0 1 0 (neg_ne_zero.mpr he) h2
    simpa using this
  have b2 : Z 0 0 (g * e) := by
    have := hs (g * e) 0 0 1 (mul_ne_zero hg he) h3
    simpa using this
  have b3 : Z 0 (-e) (g * e) := by
    have := ha 0 (-e) 0 0 0 (g * e) (by ring) b1 b2
    simpa using this
  have hdot : 1 * 0 + e * (-e) + e / g * (g * e) = 0 := by
    field_simp
    ring
  have := ha 1 e (e / g) 0 (-e) (g * e) hdot a2 b3
  simpa using this

theorem gamma_exists (e : ℝ) (h0 : 0 < e) (h1 : e < 1 / 2) : ∃ g : ℝ, g ≠ 0 ∧ e / g + g * e = 1 := by
  have hs : Real.sqrt (1 - 4 * e ^ 2) ^ 2 = 1 - 4 * e ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ Real.sqrt (1 - 4 * e ^ 2) := Real.sqrt_nonneg _
  set s := Real.sqrt (1 - 4 * e ^ 2) with hsdef
  have hg : 0 < (1 + s) / (2 * e) := by positivity
  refine ⟨(1 + s) / (2 * e), hg.ne', ?_⟩
  set g := (1 + s) / (2 * e) with hgdef
  have h2 : 2 * e * g = 1 + s := by
    rw [hgdef]; exact mul_div_cancel₀ _ (by positivity)
  have h4 : 4 * e * (e * g ^ 2 + e - g) = 0 := by
    have e1 : 4 * e * (e * g ^ 2 + e - g) = (2 * e * g) ^ 2 + 4 * e ^ 2 - 2 * (2 * e * g) := by ring
    rw [e1, h2]; linear_combination hs
  have h5 : e * g ^ 2 + e - g = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · exfalso; linarith
    · exact h
  have hg0 : g ≠ 0 := hg.ne'
  have h6 : e / g + g * e = (e * g ^ 2 + e) / g := by
    field_simp
    ring
  rw [h6, div_eq_one_iff_eq hg0]
  linarith

theorem bell_lemma (Z : ℝ → ℝ → ℝ → Prop)
    (hs : ∀ c x y z : ℝ, c ≠ 0 → Z x y z → Z (c * x) (c * y) (c * z))
    (ha : ∀ x y z x' y' z' : ℝ, x * x' + y * y' + z * z' = 0 → Z x y z → Z x' y' z' →
      Z (x + x') (y + y') (z + z'))
    (h2 : Z 0 1 0) (h3 : Z 0 0 1) (e : ℝ) (h0 : 0 < e) (h1 : e < 1 / 2) (h : Z 1 e 0) : Z 1 0 0 := by
  obtain ⟨g, hg, hge⟩ := gamma_exists e h0 h1
  have p := bell_step Z hs ha h2 h3 e g h0.ne' hg h
  have q := bell_step Z hs ha h2 h3 e (-g) h0.ne' (neg_ne_zero.mpr hg) h
  have e2 : e / -g + -g * e = -1 := by
    rw [div_neg]; linarith
  rw [hge] at p
  rw [e2] at q
  have r := ha 1 0 1 1 0 (-1) (by ring) p q
  have t := hs (1 / 2) _ _ _ (by norm_num) r
  norm_num at t
  exact t

theorem chain_angle : Real.sqrt 2 - 1 < 1 / 2 ∧ 2 * (Real.sqrt 2 - 1) = 1 - (Real.sqrt 2 - 1) ^ 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · have : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    norm_num at this ⊢; linarith
  · linear_combination h

theorem dim_two (t : ℝ) : Real.cos (3 * t) ^ 2 + Real.cos (3 * (t + Real.pi / 2)) ^ 2 = 1 := by
  have e : 3 * (t + Real.pi / 2) = (3 * t + Real.pi / 2) + Real.pi := by ring
  rw [e, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg, add_comm]
  exact Real.sin_sq_add_cos_sq (3 * t)

theorem dim_two_not_born : Real.cos (3 * (Real.pi / 6)) ^ 2 = 0 ∧ Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  constructor
  · rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num
  · rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem legendre_test : (1 + 2 * (-1 / 2) : ℚ) = 0 ∧ (1 + 2 * (3 / 8) : ℚ) ≠ 0 ∧
    (1 + 2 * (-5 / 16) : ℚ) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- `W = [[1/2, 1/10, 0], [1/10, 3/10, 0], [0, 0, 1/5]]` on `(1, ±1, 0)/√2` and the third axis. -/
theorem reconstruction : ((1 / 2 + 3 / 10) / 2 + 1 / 10 : ℚ) = 1 / 2 ∧
    ((1 / 2 + 3 / 10) / 2 - 1 / 10 : ℚ) = 3 / 10 ∧ (1 / 2 + 3 / 10 + 1 / 5 : ℚ) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem rational_scaling {V : Type*} [AddCommGroup V] (f : V → ℝ)
    (hf : ∀ a b, f (a + b) = f a + f b) (E H : V) (h : H + H = E) : f H = f E / 2 := by
  rw [← h, hf]; ring

end WikiPhysics.GleasonTheorem
