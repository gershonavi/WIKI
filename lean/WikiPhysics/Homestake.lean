import WikiPhysics.Basic

/-!
# Homestake experiment — one third of the predicted chlorine rate

* Experimental axiom: Homestake ³⁷Cl capture rate 2.56 ± 0.16 (stat) ± 0.16 (syst) SNU
  (Cleveland et al., ApJ 496, 505 (1998)); combined ±0.23, used here at 2σ: ±0.45 SNU (the
  oscillation prediction lies 1.4σ above the central value; this is stated in the article).
* Theory: with neutrino oscillations, using SNO's measured ⁸B νₑ flux (1.68 × 10⁶ cm⁻² s⁻¹),
  Borexino's ⁷Be flux (4.99 × 10⁹) with survival 0.53, and ≈ 0.33 SNU from pep + CNO:
  1.92 + 0.63 + 0.33 ≈ 2.87 SNU — inside.
* Excluded: the standard solar model without oscillations, ≈ 8.1 SNU.
* Worked numbers: ³⁷Cl atoms in 615 t of C₂Cl₄, 0.48 argon atoms per day, saturation at 24 atoms.
-/

namespace WikiPhysics.Homestake

axiom rate : ℝ
axiom rate_measured : (pm 2.56 0.45).mem rate

theorem combined_error : (0.22 : ℝ) ^ 2 < 0.16 ^ 2 + 0.16 ^ 2 ∧ (0.16 : ℝ) ^ 2 + 0.16 ^ 2 < 0.23 ^ 2 := by
  constructor <;> norm_num

theorem oscillation_within_error_bar :
    (pm 2.56 0.45).mem ((1.68e6 * 1.14e-42 + 4.99e9 * 2.38e-46 * 0.53) / 1e-36 + 0.33) := by
  constructor <;> norm_num

theorem no_oscillation_excluded : ¬ (pm 2.56 0.45).mem 8.1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- ³⁷Cl atoms: 615 t / 165.83 g/mol × N_A × 4 × 0.2424 ∈ (2.165, 2.166) × 10³⁰. -/
theorem chlorine_atoms : (2.165e30 : ℝ) < 615e6 / 165.83 * 6.02214076e23 * 4 * 0.2424 ∧
    (615e6 / 165.83 * 6.02214076e23 * 4 * 0.2424 : ℝ) < 2.166e30 := by
  constructor <;> norm_num

/-- 2.56 SNU on 2.1655 × 10³⁰ atoms: 0.478 captures per day. -/
theorem per_day : (0.478 : ℝ) < 2.56e-36 * 2.1655e30 * 86400 ∧ (2.56e-36 * 2.1655e30 * 86400 : ℝ) < 0.479 := by
  constructor <;> norm_num

/-- dN/dt = R − λN from N(0) = 0 is solved by N = (R/λ)(1 − e^{−λt}). -/
theorem saturation_solution (R λ t : ℝ) (hl : λ ≠ 0) :
    HasDerivAt (fun t => R / λ * (1 - Real.exp (-λ * t)))
      (R - λ * (R / λ * (1 - Real.exp (-λ * t)))) t := by
  have h := (((hasDerivAt_id' t).const_mul (-λ)).exp).const_sub 1 |>.const_mul (R / λ)
  refine h.congr_deriv ?_
  field_simp; ring

end WikiPhysics.Homestake
