import WikiPhysics.Basic

/-!
# Locally compact group — חבורה קומפקטית מקומית

* No experimental axiom: a mathematical subject.
* `real_lc`, `int_lc`, `circle_compact`: the basic examples, from Mathlib instances.
* `translate_compact`: a translate of a compact set is compact. `length_invariant`: Lebesgue measure of a translate.
* `mult_haar`: log(gb) − log(ga) = log b − log a. `padic_integral`: (1 − x)/(1 − x²) = 1/(1 + x), x = 1/p.
* `affine_left`, `affine_right`: the determinants a₀² and a₀ behind da db/a² and da db/a. `orthonormal`: |e_i − e_j|² = 2.
* Not proved here: existence of Haar measure in general, Pontryagin duality, the structure theorems.
* `gl_two`: det(2I)² = 16. `conv_example`: the convolution (1,1)*(1,2) as a polynomial product.
* `rotation_normalised`, `rotation_small`: the angle density (1 − cos θ)/π of a Haar-random rotation has total mass 1, and mass 1/2 − 1/π below 90°.
-/

namespace WikiPhysics.LocallyCompactGroups

open MeasureTheory

noncomputable section

theorem real_lc : LocallyCompactSpace ℝ := inferInstance
theorem int_lc : LocallyCompactSpace ℤ := inferInstance
theorem circle_compact : CompactSpace Circle := inferInstance

theorem translate_compact {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) (K : Set G)
    (hK : IsCompact K) : IsCompact ((fun x => g * x) '' K) :=
  hK.image (continuous_const.mul continuous_id)

theorem length_invariant (g : ℝ) (A : Set ℝ) : volume ((fun x => g + x) ⁻¹' A) = volume A :=
  measure_preimage_add volume g A

theorem mult_haar (g a b : ℝ) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) :
    Real.log (g * b) - Real.log (g * a) = Real.log b - Real.log a := by
  rw [Real.log_mul hg.ne' hb.ne', Real.log_mul hg.ne' ha.ne']; ring

theorem padic_integral (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : (1 - x) / (1 - x ^ 2) = 1 / (1 + x) := by
  have h2 : (1 - x) ≠ 0 := by linarith
  have h3 : (1 + x) ≠ 0 := by linarith
  have h4 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [h4, div_eq_div_iff (mul_ne_zero h2 h3) h3]; ring

theorem padic_two : (1 / (1 + 1 / 2) : ℚ) = 2 / 3 := by norm_num

/-- Left multiplication (a, b) ↦ (a₀a, a₀b + b₀) has Jacobian a₀², right multiplication (a₀a, b₀a + b) has a₀. -/
theorem affine_left (a0 : ℝ) : Matrix.det !![a0, 0; 0, a0] = a0 ^ 2 := by
  rw [Matrix.det_fin_two_of]; ring
theorem affine_right (a0 b0 : ℝ) : Matrix.det !![a0, 0; b0, 1] = a0 := by
  rw [Matrix.det_fin_two_of]; ring

theorem orthonormal : ((1 : ℝ) - 0) ^ 2 + (0 - 1) ^ 2 = 2 := by norm_num

theorem gl_two : (Matrix.det !![(2 : ℝ), 0; 0, 2]) ^ 2 = 2 ^ 4 := by
  rw [Matrix.det_fin_two_of]; norm_num

theorem conv_example (t : ℝ) : (1 + t) * (1 + 2 * t) = 1 + 3 * t + 2 * t ^ 2 := by ring

theorem angle_mass (T : ℝ) : ∫ t in (0 : ℝ)..T, (1 - Real.cos t) / Real.pi = (T - Real.sin T) / Real.pi := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun s => (s - Real.sin s) / Real.pi) ((1 - Real.cos t) / Real.pi) t := by
    intro t _
    exact ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).div_const Real.pi
  have hc : Continuous (fun t : ℝ => (1 - Real.cos t) / Real.pi) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 T)]
  simp

theorem rotation_normalised : ∫ t in (0 : ℝ)..Real.pi, (1 - Real.cos t) / Real.pi = 1 := by
  rw [angle_mass, Real.sin_pi, sub_zero, div_self Real.pi_ne_zero]

theorem rotation_small : ∫ t in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos t) / Real.pi = 1 / 2 - 1 / Real.pi := by
  have hp := Real.pi_ne_zero
  rw [angle_mass, Real.sin_pi_div_two, sub_div]
  have e : Real.pi / 2 / Real.pi = 1 / 2 := by
    rw [div_div, mul_comm, ← div_div, div_self hp]
  rw [e]

end

end WikiPhysics.LocallyCompactGroups
