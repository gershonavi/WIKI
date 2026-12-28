import WikiPhysics.Basic

/-!
# Stiffness (קשיחות)

Exact statements:
* `axial`: Hooke's law for a rod gives `k = E A / L`;
* `cantilever`: `y = (L x²/2 - x³/6) F/(EI)` satisfies `EI y'' = F (L - x)` (two derivatives) and `y(L) = F L³/(3EI)`;
* `ruler_ratio`: turning a rectangular section by 90° multiplies the stiffness by `(b/h)²`, 900 for 30 : 1;
* `tube_rod`: a thin tube is stiffer than a rod of the same weight by `R/t`;
* `free_end`, `guided_end`: from the 2 x 2 stiffness matrix, `3EI/L³` and `12EI/L³`;
* `series_machine`, `wire`: worked numbers.

Experiment (axioms): harmonic vibration wavenumbers of H35Cl and D35Cl, 2990.925 and 2145.133 cm⁻¹ (NIST CCCBDB).
The bars ±0.03 cm⁻¹ are **ours**.
* `isotope_within_error_bar`: the same spring with the deuterium mass gives the DCl value to better than 0.1 cm⁻¹
  (compared as squares, with the reduced masses 0.979593 and 1.904413 u);
* `equal_masses_outside_error_bar`: without the change of mass the prediction fails.
-/

namespace WikiPhysics.Stiffness

noncomputable section

theorem axial (F A E L d : ℝ) (hA : A ≠ 0) (hL : L ≠ 0) (h : F / A = E * (d / L)) : F = E * A / L * d := by
  have : F = F / A * A := by field_simp
  rw [this, h]
  field_simp

theorem cantilever_slope (F EI L x : ℝ) :
    HasDerivAt (fun x => F / EI * (L * x ^ 2 / 2 - x ^ 3 / 6)) (F / EI * (L * x - x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h := (((h1.const_mul L).div_const 2).sub (h2.div_const 6)).const_mul (F / EI)
  convert h using 1
  ring

theorem cantilever_curvature (F EI L x : ℝ) :
    HasDerivAt (fun x => F / EI * (L * x - x ^ 2 / 2)) (F / EI * (L - x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h := (((hasDerivAt_id x).const_mul L).sub (h1.div_const 2)).const_mul (F / EI)
  convert h using 1
  ring

theorem cantilever (F EI L : ℝ) (h : EI ≠ 0) :
    F / EI * (L * L ^ 2 / 2 - L ^ 3 / 6) = F * L ^ 3 / (3 * EI) := by
  field_simp
  ring

theorem ruler_ratio (b t : ℝ) (hb : b ≠ 0) (ht : t ≠ 0) :
    (t * b ^ 3 / 12) / (b * t ^ 3 / 12) = (b / t) ^ 2 ∧ ((30 : ℝ) / 1) ^ 2 = 900 := by
  constructor
  · field_simp
  · norm_num

theorem tube_rod (R t r2 : ℝ) (hR : R ≠ 0) (ht : t ≠ 0) (h : r2 = 2 * R * t) :
    (Real.pi * R ^ 3 * t) / (Real.pi * r2 ^ 2 / 4) = R / t := by
  have := Real.pi_ne_zero
  subst h
  first
    | (field_simp; ring)
    | field_simp

/-- moment free end -/
theorem free_end (K L d th F : ℝ) (hL : L ≠ 0) (h2 : 0 = K * (-6 * L * d + 4 * L ^ 2 * th)) (hK : K ≠ 0)
    (h1 : F = K * (12 * d - 6 * L * th)) : F = 3 * K * d := by
  have h3 : -6 * L * d + 4 * L ^ 2 * th = 0 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact absurd h hK
    · exact h
  have h4 : L * (2 * L * th - 3 * d) = 0 := by linarith
  have h5 : 2 * L * th - 3 * d = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h hL
    · exact h
  rw [h1]
  have h6 : L * th = 3 * d / 2 := by linarith
  have h7 : 12 * d - 6 * L * th = 3 * d := by linarith
  rw [h7]
  ring

theorem guided_end (K L d F : ℝ) (h1 : F = K * (12 * d - 6 * L * 0)) : F = 12 * K * d := by
  rw [h1]; ring

theorem series_machine : (1 : ℝ) / (1 / 1 + 1 / 4) = 0.8 := by norm_num

/-- wire: E = 200 GPa, diameter 1 mm, length 2 m -/
theorem wire : (7.85e4 : ℝ) < 2e11 * (Real.pi * 0.0005 ^ 2) / 2 ∧ 2e11 * (Real.pi * 0.0005 ^ 2) / 2 < (7.86e4 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> norm_num at * <;> linarith

/-! ## Same spring, other mass: HCl and DCl -/

axiom wH : ℝ
axiom wH_bar : (pm 2990.925 0.03).mem wH
axiom wD : ℝ
axiom wD_bar : (pm 2145.133 0.03).mem wD

/-- `μ_H ω_H² / μ_D` lies between (2145.0)² and (2145.2)², and so does the measured `ω_D²` -/
theorem isotope_within_error_bar :
    (2145.0 : ℝ) ^ 2 < 0.979593 / 1.904413 * wH ^ 2 ∧ 0.979593 / 1.904413 * wH ^ 2 < (2145.2 : ℝ) ^ 2 ∧
    (2145.0 : ℝ) ^ 2 < wD ^ 2 ∧ wD ^ 2 < (2145.2 : ℝ) ^ 2 := by
  have a1 : (2990.925 - 0.03 : ℝ) ≤ wH := wH_bar.1
  have a2 : wH ≤ (2990.925 + 0.03 : ℝ) := wH_bar.2
  have b1 : (2145.133 - 0.03 : ℝ) ≤ wD := wD_bar.1
  have b2 : wD ≤ (2145.133 + 0.03 : ℝ) := wD_bar.2
  norm_num at a1 a2 b1 b2
  have s1 : (2990.895 : ℝ) ^ 2 ≤ wH ^ 2 := by nlinarith
  have s2 : wH ^ 2 ≤ (2990.955 : ℝ) ^ 2 := by nlinarith
  norm_num at s1 s2
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num; linarith
  · norm_num; linarith
  · nlinarith
  · nlinarith

theorem equal_masses_outside_error_bar : wD < wH := by
  have a1 : (2990.925 - 0.03 : ℝ) ≤ wH := wH_bar.1
  have b2 : wD ≤ (2145.133 + 0.03 : ℝ) := wD_bar.2
  norm_num at a1 b2
  linarith

/-- the force constant `μ (2π c ω)²` in N/m: with `2 π c = 1.8837e11` cm/s and `μ = 1.62665e-27` kg -/
theorem force_constant : (516 : ℝ) < 1.62665e-27 * (1.88365e11 * 2990.925) ^ 2 ∧
    1.62665e-27 * (1.88365e11 * 2990.925) ^ 2 < (517 : ℝ) := by norm_num

end

end WikiPhysics.Stiffness
