import WikiPhysics.Basic

/-!
# Feynman scaling (סקיילינג פיינמן)

Experimental axioms: the CMS (2010) central charged-particle density in
non-single-diffractive pp collisions, `dN/dη|₀ = 3.48 ± 0.13` at 0.9 TeV and
`5.78 ± 0.23` at 7 TeV.

Honest outcome: Feynman scaling predicts a constant central density;
`feynman_excluded` shows the two intervals do not overlap (the density grows
by a factor `> 1.5`, `growth_factor`).

Theory checks:
* `rapidity_jacobian`: `d/dy (m_T sinh y) = m_T cosh y = E`, so `d³p/E = d²p_T dy`;
* `mass_shell`: `(m_T cosh y)² − (m_T sinh y)² = m_T²`;
* `log_plateau_ratio`: `9.55/7.50 ∈ (1.27, 1.28)` (multiplicity growth if
  only the plateau length grew).
-/

namespace WikiPhysics.FeynmanScaling

axiom d09 : ℝ
axiom d7 : ℝ
axiom d09_bounds : 3.35 ≤ d09 ∧ d09 ≤ 3.61
axiom d7_bounds : 5.55 ≤ d7 ∧ d7 ≤ 6.01

theorem feynman_excluded : d09 < d7 := by
  have := d09_bounds; have := d7_bounds; linarith

theorem growth_factor : 1.5 * d09 < d7 := by
  have := d09_bounds; have := d7_bounds; linarith

theorem rapidity_jacobian (mT y : ℝ) :
    HasDerivAt (fun t => mT * Real.sinh t) (mT * Real.cosh y) y :=
  (Real.hasDerivAt_sinh y).const_mul mT

theorem mass_shell (mT y : ℝ) : (mT * Real.cosh y) ^ 2 - (mT * Real.sinh y) ^ 2 = mT ^ 2 := by
  have := Real.cosh_sq_sub_sinh_sq y
  linear_combination mT ^ 2 * this

theorem log_plateau_ratio : (1.27 : ℝ) < 9.55 / 7.50 ∧ (9.55 / 7.50 : ℝ) < 1.28 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.FeynmanScaling
