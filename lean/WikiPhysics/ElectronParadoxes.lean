import Mathlib

/-!
# Paradoxes of the classical electron

No experimental axiom. Checked: the classical electron radius and the
Abraham–Lorentz time from CODATA inputs (as plain defs), the field-energy integral
of a charged shell, the runaway solution of the Abraham–Lorentz equation, and the
super-luminal surface speed of a "spinning classical electron".
-/

namespace WikiPhysics.ElectronParadoxes

open Real intervalIntegral

/-- `e² / (ε0 m c²)` ∈ (3.541, 3.542) × 10⁻¹⁴ m; divided by 4π this is r_e. -/
theorem re_times_4pi : (3.541e-14:ℝ) < (1.602176634e-19) ^ 2 / (8.8541878128e-12 * 9.1093837015e-31 * 299792458 ^ 2) ∧
    (1.602176634e-19:ℝ) ^ 2 / (8.8541878128e-12 * 9.1093837015e-31 * 299792458 ^ 2) < 3.542e-14 := by
  constructor <;> norm_num

/-- Classical electron radius `r_e ∈ (2.817, 2.819) × 10⁻¹⁵ m`. -/
theorem classical_radius (K : ℝ) (h1 : 3.541e-14 < K) (h2 : K < 3.542e-14) :
    2.817e-15 < K / (4 * π) ∧ K / (4 * π) < 2.819e-15 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 4 * π := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Field energy outside a charged shell: `∫_R^{R'} dr / r² = 1/R - 1/R'`
(→ 1/R as R' → ∞; diverges as R → 0). -/
theorem shell_energy (R R' : ℝ) (hR : 0 < R) (hR' : R ≤ R') :
    ∫ r in R..R', (r ^ 2)⁻¹ = 1 / R - 1 / R' := by
  have hF : ∀ x ∈ Set.uIcc R R', HasDerivAt (fun r : ℝ => -r⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rw [Set.uIcc_of_le hR'] at hx; linarith [hx.1]
    simpa using (hasDerivAt_inv hx0).neg
  rw [integral_eq_sub_of_hasDerivAt hF]
  · ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [Set.uIcc_of_le hR'] at hx
    have : 0 < x := by linarith [hx.1]
    exact pow_ne_zero 2 this.ne'

/-- Abraham–Lorentz runaway: `a(t) = a0 e^{t/τ}` satisfies `a = τ ȧ` with no force. -/
theorem runaway (a0 τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun t => a0 * Real.exp (t / τ)) (a0 * Real.exp (t / τ) / τ) t := by
  have h1 : HasDerivAt (fun t : ℝ => t / τ) (1 / τ) t := by
    simpa using (hasDerivAt_id t).div_const τ
  have h := h1.exp.const_mul a0
  convert h using 1
  first | ring | (field_simp; ring) | field_simp

/-- Abraham–Lorentz time `τ0 = 2 r_e / (3c)` ∈ (6.26, 6.27) × 10⁻²⁴ s. -/
theorem tau0 : (6.26e-24:ℝ) < 2 * 2.8179403262e-15 / (3 * 299792458) ∧
    2 * 2.8179403262e-15 / (3 * 299792458) < (6.27e-24:ℝ) := by
  constructor <;> norm_num

/-- Spinning classical sphere of radius r_e with spin ħ/2: surface speed
`(5/4) ħ / (m r_e)` exceeds 170 c. -/
theorem spin_speed : 170 * 299792458 < (5/4 : ℝ) * 1.054571817e-34 / (9.1093837015e-31 * 2.8179403262e-15) := by
  norm_num

end WikiPhysics.ElectronParadoxes
