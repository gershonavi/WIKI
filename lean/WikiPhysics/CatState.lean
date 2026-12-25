import WikiPhysics.Basic

/-!
# Cat state (מצב חתול)

**No experimental axiom.** The article's numbers (photon-number distribution of an even
cat with `α = 1`, parity after 1 % loss at `α = 10`) are evaluations of the formulas.

Exact checks:
* `norm_sq_sum`: for unit vectors `u, v` of a real inner-product space with overlap `c`,
  `‖u ± v‖² = 2(1 ± c)` — the normalisation `𝒩± = [2(1 ± e^{−2|α|²})]^{−1/2}` with
  `c = ⟨α|−α⟩ = e^{−2|α|²}`;
* `even_weight`: `2e^{−x}/(1 + e^{−2x}) = 1/cosh x`, so the even cat has
  `P(n) = (xⁿ/n!)/cosh x` for even `n` (`x = |α|²`);
* `even_cat_normalised`: these probabilities sum to 1 (series of `cosh`);
* `alpha_one`: for `α = 1`, `P(0) = 1/cosh 1 ∈ (0.6480, 0.6481)`;
* `parity_after_loss`: with coherence `e^{−2η|α|²} = e^{−2}` (`α = 10`, `η = 1 %`) the even
  population `(1 + e^{−2})/2 ∈ (0.5676, 0.5677)`.
-/

namespace WikiPhysics.CatState

theorem norm_sq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u + v‖ ^ 2 = 2 * (1 + inner ℝ u v) ∧ ‖u - v‖ ^ 2 = 2 * (1 - inner ℝ u v) := by
  constructor
  · rw [norm_add_sq_real, hu, hv]; ring
  · rw [norm_sub_sq_real, hu, hv]; ring

theorem even_weight (x : ℝ) : 2 * Real.exp (-x) / (1 + Real.exp (-(2 * x))) = 1 / Real.cosh x := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (-x) := Real.exp_pos _
  have hq : 0 < Real.exp x := Real.exp_pos _
  rw [h1]
  field_simp
  nlinarith [h2]

theorem even_cat_normalised (x : ℝ) :
    HasSum (fun n : ℕ => x ^ (2 * n) / ((2 * n).factorial : ℝ) / Real.cosh x) 1 := by
  have h := (Real.hasSum_cosh x).div_const (Real.cosh x)
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [div_self hc] at h
  exact h

theorem alpha_one : (0.6480:ℝ) < 1 / Real.cosh 1 ∧ 1 / Real.cosh 1 < 0.6481 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hm : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg]; ring
  have hp : 0 < Real.exp 1 := Real.exp_pos 1
  have hc : Real.cosh 1 = (Real.exp 1 + 1 / Real.exp 1) / 2 := by rw [Real.cosh_eq, hm]
  have hi1 : 1 / Real.exp 1 < 0.36788 := by rw [div_lt_iff₀ hp]; nlinarith
  have hi2 : (0.36787:ℝ) < 1 / Real.exp 1 := by rw [lt_div_iff₀ hp]; nlinarith
  have c1 : (1.54307:ℝ) < Real.cosh 1 := by rw [hc]; linarith
  have c2 : Real.cosh 1 < (1.54309:ℝ) := by rw [hc]; linarith
  have cp : 0 < Real.cosh 1 := by linarith
  constructor
  · rw [lt_div_iff₀ cp]; nlinarith
  · rw [div_lt_iff₀ cp]; nlinarith

theorem parity_after_loss :
    (0.5676:ℝ) < (1 + Real.exp (-2)) / 2 ∧ (1 + Real.exp (-2)) / 2 < 0.5677 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hp : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp (-2) = 1 / (Real.exp 1 * Real.exp 1) := by
    rw [show (-2:ℝ) = -(1 + 1) by norm_num, Real.exp_neg, Real.exp_add]; ring
  have hpp : 0 < Real.exp 1 * Real.exp 1 := by positivity
  have a1 : 1 / (Real.exp 1 * Real.exp 1) < 0.13534 := by rw [div_lt_iff₀ hpp]; nlinarith
  have a2 : (0.13533:ℝ) < 1 / (Real.exp 1 * Real.exp 1) := by rw [lt_div_iff₀ hpp]; nlinarith
  rw [h2]
  constructor <;> linarith

end WikiPhysics.CatState
