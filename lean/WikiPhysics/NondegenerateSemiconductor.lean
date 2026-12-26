import WikiPhysics.Basic

/-!
# Nondegenerate semiconductor (מוליך למחצה לא מנוון)

No experimental axiom. Effective densities of states, the band gap and the doping are input
numbers.

Exact checks:
* the Fermi–Dirac occupation `1/(1 + eˣ)` lies between `e⁻ˣ(1 - e⁻ˣ)` and the Boltzmann factor
  `e⁻ˣ`, so the relative error of the Boltzmann approximation is at most `e⁻ˣ`;
* at `x = 3` this error is below 5 % (`e⁻³ < 0.05`);
* mass-action law: with `n = N_c e^{-(E_c - E_F)/kT}` and `p = N_v e^{-(E_F - E_v)/kT}` the product
  `n p = N_c N_v e^{-(E_c - E_v)/kT}` does not depend on the Fermi level;
* the doping limit `N_c e⁻³` for `N_c = 2.8 × 10¹⁹ cm⁻³` is below `1.4 × 10¹⁸ cm⁻³`.
-/

namespace WikiPhysics.NondegenerateSemiconductor

open Real

theorem fermi_le_boltzmann (x : ℝ) : 1 / (1 + exp x) ≤ exp (-x) := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (exp_pos x) (by linarith)

theorem boltzmann_error_lower (x : ℝ) : exp (-x) * (1 - exp (-x)) ≤ 1 / (1 + exp x) := by
  rw [exp_neg]
  set y := exp x with hy
  have hy0 : 0 < y := exp_pos x
  have hinv : y⁻¹ * y = 1 := inv_mul_cancel₀ hy0.ne'
  rw [le_div_iff₀ (by linarith)]
  have key : y⁻¹ * (1 - y⁻¹) * (1 + y) = 1 - y⁻¹ ^ 2 := by
    linear_combination (1 - y⁻¹) * hinv
  rw [key]
  nlinarith [sq_nonneg y⁻¹]

theorem exp_three_gt : (20 : ℝ) < exp 3 := by
  have h3 : exp 3 = exp 1 * exp 1 * exp 1 := by
    rw [← exp_add, ← exp_add]; norm_num
  have he := exp_one_gt_d9
  have h1 : (2.718 : ℝ) < exp 1 := by linarith
  have h2 : (7.387 : ℝ) < exp 1 * exp 1 := by nlinarith
  rw [h3]
  nlinarith

theorem exp_neg_three_lt : exp (-3) < (0.05 : ℝ) := by
  have h := exp_three_gt
  rw [exp_neg, inv_eq_one_div, div_lt_iff₀ (by linarith)]
  linarith

/-- Mass-action law: `n p` is independent of the Fermi level. -/
theorem mass_action (Nc Nv Ec Ev EF kT : ℝ) :
    (Nc * exp (-(Ec - EF) / kT)) * (Nv * exp (-(EF - Ev) / kT))
      = Nc * Nv * exp (-(Ec - Ev) / kT) := by
  have hsum : -(Ec - EF) / kT + -(EF - Ev) / kT = -(Ec - Ev) / kT := by ring
  rw [← hsum, exp_add]
  ring

/-- The nondegeneracy limit for n-Si at 300 K: `N_c e⁻³ < 1.4 × 10¹⁸` with `N_c = 2.8 × 10¹⁹`. -/
theorem doping_limit : (2.8e19 : ℝ) * exp (-3) < 1.4e18 := by
  have h := exp_neg_three_lt
  nlinarith

end WikiPhysics.NondegenerateSemiconductor
