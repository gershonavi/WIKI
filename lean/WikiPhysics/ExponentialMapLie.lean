import WikiPhysics.Basic

/-!
# Exponential map (Lie theory) — העתקה מעריכית (תורת לי)

**No experimental axiom**: this is a mathematical article. The file checks, entry by entry
(2×2 matrices written as four real numbers), the computations of the article:

* `traceless_square`: for `X = [[a, b], [c, −a]]`, `X² = (a² + bc)·I = −det(X)·I`
  (Cayley–Hamilton for traceless 2×2 matrices).
* `trace_cos_ge`, `trace_cosh_ge`: the trace of `exp X` in sl(2,ℝ) is `2 cos √|δ|` (δ < 0),
  `2` (δ = 0) or `2 cosh √δ` (δ > 0); each is `≥ −2`.
* `not_in_image`: `diag(−2, −1/2)` has determinant 1 and trace `−5/2 < −2`, so it is in SL(2,ℝ)
  but not of the form `exp X`.
* `rotation_quarter`: `exp((π/2)J) = cos(π/2) I + sin(π/2) J` has entries (0, −1, 1, 0).
* `spin_sign`: `exp(−i (2π/2) n·σ) = cos π · I = −I` (the scalar part).
* `bch_counterexample`: `e^X e^Y = [[1,1],[0,1]]·[[1,0],[1,1]] = [[2,1],[1,1]]`, trace 3,
  while `e^{X+Y} = cosh 1 · I + sinh 1 · (X+Y)` has trace `2 cosh 1 > 3.08`; so they differ.
* `nilpotent_exp`: for `N = [[0,1],[0,0]]`, `N² = 0`, so `exp(tN) = I + tN` (entries).
* `det_exp_example`: for `X = diag(1, 2)`, `det(exp X) = e·e² = e³ = exp(tr X)`.
* Rodrigues' formula for SO(3) is derived in the article but **not** checked here.
-/

namespace WikiPhysics.ExponentialMapLie

noncomputable section

/-- product of 2×2 matrices given as (p q; r s) -/
def m11 (p q r s p' q' r' s' : ℝ) : ℝ := p * p' + q * r'
def m12 (p q r s p' q' r' s' : ℝ) : ℝ := p * q' + q * s'
def m21 (p q r s p' q' r' s' : ℝ) : ℝ := r * p' + s * r'
def m22 (p q r s p' q' r' s' : ℝ) : ℝ := r * q' + s * s'

theorem traceless_square (a b c : ℝ) :
    m11 a b c (-a) a b c (-a) = a ^ 2 + b * c ∧ m12 a b c (-a) a b c (-a) = 0 ∧
    m21 a b c (-a) a b c (-a) = 0 ∧ m22 a b c (-a) a b c (-a) = a ^ 2 + b * c ∧
    -(a * (-a) - b * c) = a ^ 2 + b * c := by
  unfold m11 m12 m21 m22
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem trace_cos_ge (x : ℝ) : -2 ≤ 2 * Real.cos x := by
  have := Real.neg_one_le_cos x; linarith

theorem trace_cosh_ge (x : ℝ) : -2 ≤ 2 * Real.cosh x := by
  have := Real.cosh_pos x; linarith

theorem not_in_image : (-2 : ℝ) * (-1 / 2) - 0 * 0 = 1 ∧ (-2 : ℝ) + (-1 / 2) = -5 / 2 ∧
    (-5 / 2 : ℝ) < -2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem rotation_quarter :
    Real.cos (Real.pi / 2) * 1 + Real.sin (Real.pi / 2) * 0 = 0 ∧
    Real.cos (Real.pi / 2) * 0 + Real.sin (Real.pi / 2) * (-1) = -1 ∧
    Real.cos (Real.pi / 2) * 0 + Real.sin (Real.pi / 2) * 1 = 1 := by
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem spin_sign : Real.cos (2 * Real.pi / 2) = -1 := by
  rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]

theorem bch_counterexample :
    m11 1 1 0 1 1 0 1 1 = 2 ∧ m12 1 1 0 1 1 0 1 1 = 1 ∧ m21 1 1 0 1 1 0 1 1 = 1 ∧
    m22 1 1 0 1 1 0 1 1 = 1 ∧ (3.08 : ℝ) < 2 * Real.cosh 1 := by
  unfold m11 m12 m21 m22
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [Real.cosh_eq]
  have he := Real.exp_one_gt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg]; ring
  rw [hinv]
  have : 1 / Real.exp 1 > 0 := by positivity
  have hprod : Real.exp 1 * (1 / Real.exp 1) = 1 := by field_simp
  nlinarith [hprod]

theorem nilpotent_exp (t : ℝ) :
    m11 0 1 0 0 0 1 0 0 = 0 ∧ m12 0 1 0 0 0 1 0 0 = 0 ∧ m21 0 1 0 0 0 1 0 0 = 0 ∧
    m22 0 1 0 0 0 1 0 0 = 0 ∧ (1 + t * 0 = 1 ∧ 0 + t * 1 = t) := by
  unfold m11 m12 m21 m22
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by ring, by ring⟩

theorem det_exp_example : Real.exp 1 * Real.exp 2 - 0 * 0 = Real.exp (1 + 2) := by
  rw [Real.exp_add]; ring

end

end WikiPhysics.ExponentialMapLie
