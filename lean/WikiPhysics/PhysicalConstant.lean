import WikiPhysics.Basic

/-!
# Physical constant — קבוע פיזיקלי

* Experimental axioms (published CODATA 2022 bars): ε₀ = 8.8541878188(14) × 10⁻¹² F/m and α = 0.0072973525643(11).
  `alpha_within_error_bar`: e²/(4πε₀ħc) = e²/(2ε₀hc) agrees with α to better than 10⁻⁸ (absolute), that is about 1 ppm.
  The two values are not independent: CODATA derives ε₀ from α. The full 10⁻¹⁰ precision is not tested.
* `planck_exponents`: the only exponents that make a length from ħ, G, c. `planck_length`: its square.
* `force_ratio`, `alpha_cgs`, `two_alphas`, `drift`, `neutron`: worked numbers.
-/

namespace WikiPhysics.PhysicalConstant

noncomputable section

axiom eps0 : ℝ
/-- CODATA 2022: 8.8541878188(14) × 10⁻¹² F/m. -/
axiom eps0_bar : 8.8541878174e-12 ≤ eps0 ∧ eps0 ≤ 8.8541878202e-12

axiom alpha : ℝ
/-- CODATA 2022: 0.0072973525643(11). -/
axiom alpha_bar : 0.0072973525632 ≤ alpha ∧ alpha ≤ 0.0072973525654

/-- e²/(4πε₀ħc), with ħ = h/2π, is e²/(2ε₀hc). -/
def alphaTheory : ℝ := e ^ 2 / (2 * eps0 * h * c)

theorem alpha_formula (x hb cc E : ℝ) :
    E ^ 2 / (4 * Real.pi * x * (hb / (2 * Real.pi)) * cc) = E ^ 2 / (2 * x * hb * cc) := by
  have hp := Real.pi_ne_zero
  congr 1; field_simp; try ring

theorem alpha_within_error_bar : |alphaTheory - alpha| ≤ 1e-8 := by
  obtain ⟨h1, h2⟩ := eps0_bar
  obtain ⟨h3, h4⟩ := alpha_bar
  have hpos : 0 < eps0 := lt_of_lt_of_le (by norm_num) h1
  have hd : 0 < 2 * eps0 * h * c := by unfold h c; positivity
  have h5 : (0.00729735 : ℝ) ≤ alphaTheory := by
    unfold alphaTheory; rw [le_div_iff₀ hd]; unfold e h c; nlinarith
  have h6 : alphaTheory ≤ (0.00729736 : ℝ) := by
    unfold alphaTheory; rw [div_le_iff₀ hd]; unfold e h c; nlinarith
  rw [abs_le]; constructor <;> linarith

theorem planck_exponents (a b d : ℚ) (h1 : a - b = 0) (h2 : 2 * a + 3 * b + d = 1) (h3 : -a - 2 * b - d = 0) :
    a = 1 / 2 ∧ b = 1 / 2 ∧ d = -3 / 2 := by
  refine ⟨by linarith, by linarith, by linarith⟩

theorem planck_length : (1.61e-35 : ℝ) ^ 2 < 1.054572e-34 * 6.6743e-11 / c ^ 3 ∧
    1.054572e-34 * 6.6743e-11 / c ^ 3 < (1.62e-35 : ℝ) ^ 2 := by unfold c; constructor <;> norm_num

theorem force_ratio : (2.26e39 : ℝ) < 2.30708e-28 / (6.6743e-11 * 1.67262e-27 * 9.10938e-31) ∧
    2.30708e-28 / (6.6743e-11 * 1.67262e-27 * 9.10938e-31) < (2.28e39 : ℝ) := by constructor <;> norm_num

theorem alpha_cgs : (0.007297 : ℝ) < 4.8032e-10 ^ 2 / (1.05457e-27 * 2.99792e10) ∧
    4.8032e-10 ^ 2 / (1.05457e-27 * 2.99792e10) < (0.007298 : ℝ) := by constructor <;> norm_num

/-- 137.035999206(11) against 137.035999166(15): between 2.1 and 2.2 combined standard deviations. -/
theorem two_alphas : (2.1 : ℝ) ^ 2 * (11 ^ 2 + 15 ^ 2) < (206 - 166) ^ 2 ∧
    ((206 - 166) ^ 2 : ℝ) < (2.2 : ℝ) ^ 2 * (11 ^ 2 + 15 ^ 2) := by constructor <;> norm_num

theorem drift : (1.4e-17 : ℝ) < 1e-7 / 7e9 ∧ 1e-7 / 7e9 < (1.5e-17 : ℝ) := by constructor <;> norm_num

theorem neutron : (1.293 - 0.511 : ℝ) = 0.782 := by norm_num

end

end WikiPhysics.PhysicalConstant
