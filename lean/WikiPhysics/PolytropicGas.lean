import WikiPhysics.Basic

/-!
# Polytropic gas (גז פוליטרופי)

**No experimental axiom**: the Lane–Emden model is checked analytically; the
comparison of the N = 3 solar model with the standard solar model in the article
is qualitative (factor ~2).

Checks:
* `n0_solution`: `θ = 1 − ξ²/6` gives `ξ²θ' = −ξ³/3`, whose derivative is
  `−ξ² = −ξ² θ⁰` (the N = 0 equation), and `θ(√6) = 0`;
* `n1_flux_deriv`: `HasDerivAt (ξ ↦ ξ cos ξ − sin ξ) (−ξ sin ξ)` — i.e. for
  `θ = sin ξ/ξ`, `(ξ²θ')' = −ξ²θ` (the N = 1 equation);
* `n1_surface`: `π cos π − sin π = −π`, so `θ'(π) = −1/π`;
* `n1_density_ratio`: `π²/3 ∈ (3.289, 3.291)`.
-/

namespace WikiPhysics.PolytropicGas

theorem n0_solution (ξ : ℝ) :
    ξ ^ 2 * (-(ξ / 3)) = -(ξ ^ 3 / 3) ∧ (1 - (Real.sqrt 6) ^ 2 / 6 : ℝ) = 0 := by
  constructor
  · ring
  · rw [Real.sq_sqrt (by norm_num)]; norm_num

theorem n0_flux_deriv (ξ : ℝ) : HasDerivAt (fun x : ℝ => -(x ^ 3 / 3)) (-(ξ ^ 2)) ξ := by
  have h := ((hasDerivAt_pow 3 ξ).div_const 3).neg
  convert h using 1; push_cast; ring

theorem n1_flux_deriv (ξ : ℝ) :
    HasDerivAt (fun x : ℝ => x * Real.cos x - Real.sin x) (-(ξ * Real.sin ξ)) ξ := by
  have h := ((hasDerivAt_id' ξ).mul (Real.hasDerivAt_cos ξ)).sub (Real.hasDerivAt_sin ξ)
  convert h using 1; ring

/-- `ξ² θ` for `θ = sin ξ / ξ` is `ξ sin ξ`, matching the derivative above. -/
theorem n1_rhs (ξ : ℝ) (hξ : ξ ≠ 0) : ξ ^ 2 * (Real.sin ξ / ξ) = ξ * Real.sin ξ := by
  first | (field_simp; ring) | field_simp

theorem n1_surface : Real.pi * Real.cos Real.pi - Real.sin Real.pi = -Real.pi := by
  simp

theorem n1_density_ratio : 3.289 < Real.pi ^ 2 / 3 ∧ Real.pi ^ 2 / 3 < 3.291 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

end WikiPhysics.PolytropicGas
