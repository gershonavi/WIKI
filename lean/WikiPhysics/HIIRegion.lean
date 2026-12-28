import WikiPhysics.Basic

/-!
# H II region — אזור H II

* Experimental axiom: the vacuum wavelength of Hα, 656.46 nm, with a bar of 0.05 nm that is OURS
  (the fine structure is a few hundredths of a nm). `halpha_within_error_bar`: Rydberg's formula falls inside.
* `threshold`: hc/13.598 eV = 91.2 nm. `stromgren_cube`: R³ of the example. `stromgren_scaling`: Q = (4π/3)R³n²α.
* `recombination_time`, `protons`, `neutral`, `sound_speed`, `luminosity`: the worked numbers.
* `spitzer`: d/dt of the integrated law u = R^{7/4} is consistent: a linear function solves u' = 7/4 c R_S^{3/4}.
* α_B, σ and Q = 10⁴⁹ are rounded literature inputs, not checked.
-/

namespace WikiPhysics.HIIRegion

noncomputable section

theorem threshold : (91.1e-9 : ℝ) < h * c / (13.598 * e) ∧ h * c / (13.598 * e) < (91.2e-9 : ℝ) := by
  unfold h c e; constructor <;> norm_num

/-- Vacuum wavelength of Hα, nm. -/
axiom lamHa : ℝ
/-- 656.46 ± 0.05 nm (our bar). -/
axiom lamHa_bar : 656.41 ≤ lamHa ∧ lamHa ≤ 656.51

def RH : ℝ := 1.09678e7
def rydberg : ℝ := 1 / (RH * (1 / 2 ^ 2 - 1 / 3 ^ 2)) * 1e9

theorem halpha_within_error_bar : 656.41 ≤ rydberg ∧ rydberg ≤ 656.51 ∧ |rydberg - lamHa| ≤ 0.1 := by
  obtain ⟨h1, h2⟩ := lamHa_bar
  have h3 : (656.41 : ℝ) ≤ rydberg := by unfold rydberg RH; norm_num
  have h4 : rydberg ≤ (656.51 : ℝ) := by unfold rydberg RH; norm_num
  refine ⟨h3, h4, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem stromgren_scaling (Q n a R : ℝ) (hn : n ≠ 0) (ha : a ≠ 0)
    (h : Q = 4 * Real.pi / 3 * R ^ 3 * n ^ 2 * a) : R ^ 3 = 3 * Q / (4 * Real.pi * n ^ 2 * a) := by
  have hp := Real.pi_ne_zero
  rw [h, eq_div_iff (by positivity)]; ring

theorem stromgren_cube : (9.71e18 : ℝ) ^ 3 < 3e49 / (4 * Real.pi * 100 ^ 2 * 2.6e-13) ∧
    3e49 / (4 * Real.pi * 100 ^ 2 * 2.6e-13) < (9.73e18 : ℝ) ^ 3 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 4 * Real.pi * 100 ^ 2 * 2.6e-13 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; norm_num at *; linarith
  · rw [div_lt_iff₀ hp]; norm_num at *; linarith

theorem recombination_time : (1210 : ℝ) < 1 / (100 * 2.6e-13) / 3.156e7 ∧
    1 / (100 * 2.6e-13) / 3.156e7 < (1220 : ℝ) := by constructor <;> norm_num

theorem protons : (320 : ℝ) < 1e49 / (100 * 2.6e-13) * 1.6726e-27 / 1.989e30 ∧
    1e49 / (100 * 2.6e-13) * 1.6726e-27 / 1.989e30 < (325 : ℝ) := by constructor <;> norm_num

theorem neutral : (2e4 : ℝ) < 1e49 * 6.3e-18 / (4 * 3.1416 * (3.086e18) ^ 2 * 100 * 2.6e-13) ∧
    1e49 * 6.3e-18 / (4 * 3.1416 * (3.086e18) ^ 2 * 100 * 2.6e-13) < (2.1e4 : ℝ) := by constructor <;> norm_num

theorem sound_speed : (11600 : ℝ) ^ 2 < kB * 1e4 / (0.6 * 1.6735e-27) ∧
    kB * 1e4 / (0.6 * 1.6735e-27) < (11800 : ℝ) ^ 2 := by unfold kB; constructor <;> norm_num

theorem spitzer (k u0 t : ℝ) : HasDerivAt (fun s => u0 + k * s) k t := by
  simpa using ((hasDerivAt_id t).const_mul k).const_add u0

theorem luminosity : (3500 : ℝ) < 0.45 * 1e49 * 3.03e-19 / 3.828e26 ∧
    0.45 * 1e49 * 3.03e-19 / 3.828e26 < (3600 : ℝ) := by constructor <;> norm_num

end

end WikiPhysics.HIIRegion
