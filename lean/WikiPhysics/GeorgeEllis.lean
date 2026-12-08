import WikiPhysics.Basic

/-!
# George F. R. Ellis — how flat is the FLRW universe?

* Experimental axiom: spatial curvature from Planck 2018 + BAO, Ω_K = 0.001 ± 0.002
  (Planck Collaboration, A&A 641, A6 (2020)).
* Theory: flat FLRW after inflation, |Ω_K| ~ 10⁻⁵ (we check Ω_K = 0 and 10⁻⁵) — inside.
* Excluded: an open universe without dark energy, Ω_K = 1 − 0.31 = 0.69.
* Worked identities: Raychaudhuri focusing 1/θ ≥ 1/θ₀ + τ/3 ⇒ caustic by τ = 3/|θ₀|; the age bound 1/H₀;
  the Ellis–Baldwin kinematic dipole [2 + x(1 + α)]β.
-/

namespace WikiPhysics.GeorgeEllis

axiom OmegaK : ℝ
axiom OmegaK_measured : (pm 0.001 0.002).mem OmegaK

theorem flat_within_error_bar : (pm 0.001 0.002).mem 0 ∧ (pm 0.001 0.002).mem 1e-5 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

theorem open_no_lambda_excluded : ¬ (pm 0.001 0.002).mem (1 - 0.31) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Focusing: if 1/θ ≥ 1/θ₀ + τ/3 with θ₀ < 0, then at τ = 3/|θ₀| the right side is 0. -/
theorem caustic_time (θ0 : ℝ) (h : θ0 < 0) : 1 / θ0 + (3 / (-θ0)) / 3 = 0 := by
  have : θ0 ≠ 0 := ne_of_lt h
  field_simp <;> ring

/-- 1/H₀ for H₀ = 67.4 km/s/Mpc is 14.5 Gyr (1 Mpc = 3.0857 × 10¹⁹ km, 1 Gyr = 3.15576 × 10¹⁶ s). -/
theorem hubble_time : (14.50 : ℝ) < 3.0857e19 / 67.4 / 3.15576e16 ∧ (3.0857e19 / 67.4 / 3.15576e16 : ℝ) < 14.51 := by
  constructor <;> norm_num

/-- Ellis–Baldwin: β = 369.82/299792.458; D = 3.75β ≈ 0.0046 (radio), [2 + 1.7·2.26]β ≈ 0.0072 (CatWISE). -/
theorem kinematic_dipole : (0.00462 : ℝ) < 3.75 * (369.82 / 299792.458) ∧ (3.75 * (369.82 / 299792.458) : ℝ) < 0.00463 ∧
    (0.0072 : ℝ) < (2 + 1.7 * 2.26) * (369.82 / 299792.458) ∧ ((2 + 1.7 * 2.26) * (369.82 / 299792.458) : ℝ) < 0.00721 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.GeorgeEllis
