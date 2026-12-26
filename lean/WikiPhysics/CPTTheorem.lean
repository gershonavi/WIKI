import WikiPhysics.Basic

/-!
# CPT theorem — משפט CPT

Checks of the derivations in the article:
* `rotation_pi`: the Euclidean rotation by π in the (x, t_E) plane is `(x, t) ↦ (−x, −t)`
  (cos π = −1, sin π = 0), i.e. the combined PT reflection;
* `double_cpt_fermion`: applying the reflection twice is a rotation by 2π, which multiplies a
  spin-½ amplitude by `exp(iπ) = −1` (and an integer-spin amplitude by `exp(2πi) = 1`);
* `tensor_sign`: under CPT a tensor with `n` Lorentz indices picks up `(−1)ⁿ`; a Lorentz-scalar
  term in the Lagrangian contracts an even number `2k` of indices, so its sign is `(−1)^(2k) = 1`;
* `kaon_bound`: the bound |m(K⁰) − m(K̄⁰)|/m < 6·10⁻¹⁹ with m = 497.611 MeV means
  |Δm| < 2.99·10⁻¹⁶ MeV, and `kaon_vs_planck`: m_K/M_Pl ∈ (4.0, 4.1)·10⁻²⁰ for
  M_Pl = 1.22·10¹⁹ GeV (inputs; quoted approximately in the article).

**Experimental axiom (published bar, quoted from memory).** The antiproton-to-proton
charge-to-mass ratio (BASE, 2022): `R = −1.000000000003 ± 0.000000000016`.
`cpt_within_error_bar`: the CPT prediction R = −1 lies inside.
-/

namespace WikiPhysics.CPTTheorem

theorem rotation_pi (x t : ℝ) :
    Real.cos Real.pi * x - Real.sin Real.pi * t = -x ∧ Real.sin Real.pi * x + Real.cos Real.pi * t = -t := by
  simp [Real.cos_pi, Real.sin_pi]

theorem double_cpt_fermion :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) = -1 ∧
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1) = 1 := by
  constructor
  · rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = (Real.pi : ℂ) * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  · rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 = 2 * (Real.pi : ℂ) * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I

theorem tensor_sign (k : ℕ) : (-1 : ℤ) ^ (2 * k) = 1 := by
  rw [pow_mul]; norm_num

theorem kaon_bound : (6e-19 : ℝ) * 497.611 < 2.99e-16 := by norm_num

theorem kaon_vs_planck : (4.0e-20 : ℝ) < 0.497611 / 1.22e19 ∧ (0.497611 : ℝ) / 1.22e19 < 4.1e-20 := by
  norm_num

/-- Measured antiproton/proton charge-to-mass ratio. -/
axiom qmRatio : ℝ
/-- BASE (2022): −1.000000000003(16). -/
axiom qmRatio_bar : (pm (-1.000000000003) 0.000000000016).mem qmRatio

theorem cpt_within_error_bar : (pm (-1.000000000003) 0.000000000016).mem (-1) := by
  constructor <;> norm_num

end WikiPhysics.CPTTheorem
