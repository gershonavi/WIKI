import WikiPhysics.Basic

/-!
# Outline of fluid dynamics — the von Kármán constant of the logarithmic law of the wall

* Experimental axiom: Bailey, Vallikivi, Hultmark & Smits (2014, J. Fluid Mech. 749, 79–98)
  combined five data sets from the Princeton Superpipe and gave the best estimate of the von Kármán
  constant in smooth-pipe flow as κ = 0.40 ± 0.02. The bar is their stated uncertainty of the
  estimate (mostly instrumental: friction velocity, wall position, choice of fit range), not a
  purely statistical error.
* Within: the classical value 0.41 (Coles), the boundary-layer value 0.384 (Nagib & Chauhan /
  Monkewitz) and the DNS pipe value 0.387.
* Excluded: the first Superpipe value 0.436 (Zagarola & Smits 1998), later traced to
  Pitot-tube corrections.
* Consequence: 1/κ, the slope of U⁺ against ln y⁺, lies between 2.38 and 2.64.
* Worked example (water at 20 °C, ν = 1.0034 × 10⁻⁶ m²/s, pipe D = 0.1 m, mean speed 2 m/s):
  Re = 199 322 (turbulent), and with Darcy friction factor f = 0.01565 the pressure gradient
  f ρ U²/(2D) lies between 312 and 313 Pa per metre.
-/

namespace WikiPhysics.OutlineOfFluidDynamics

axiom kappa : ℝ
axiom bailey2014 : (pm 0.40 0.02).mem kappa

theorem classical_041_within_error_bar : (pm 0.40 0.02).mem (0.41 : ℝ) := by
  constructor <;> norm_num

theorem boundary_layer_0384_within_error_bar : (pm 0.40 0.02).mem (0.384 : ℝ) := by
  constructor <;> norm_num

theorem dns_pipe_0387_within_error_bar : (pm 0.40 0.02).mem (0.387 : ℝ) := by
  constructor <;> norm_num

theorem superpipe_1998_excluded : ¬ (pm 0.40 0.02).mem (0.436 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem log_slope_window : 2.38 < 1 / kappa ∧ 1 / kappa < 2.64 := by
  obtain ⟨h1, h2⟩ := bailey2014
  change (0.40 : ℝ) - 0.02 ≤ kappa at h1
  change kappa ≤ (0.40 : ℝ) + 0.02 at h2
  have hk : 0 < kappa := by linarith
  constructor
  · rw [lt_div_iff₀ hk]; linarith
  · rw [div_lt_iff₀ hk]; linarith

/-- Reynolds number of the worked example. -/
noncomputable def reynolds : ℝ := 2 * 0.1 / 1.0034e-6

theorem example_turbulent : 199000 < reynolds ∧ reynolds < 200000 ∧ 4000 < reynolds := by
  unfold reynolds; refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Darcy–Weisbach pressure gradient, Pa/m. -/
noncomputable def pressureGradient : ℝ := 0.01565 * 998.21 * 2 ^ 2 / (2 * 0.1)

theorem pressure_gradient_window : 312 < pressureGradient ∧ pressureGradient < 313 := by
  unfold pressureGradient; constructor <;> norm_num

end WikiPhysics.OutlineOfFluidDynamics
