import WikiPhysics.Basic

/-!
# Fermi energy — אנרגיית פרמי

* Experimental axioms: the electronic heat-capacity coefficients of silver, 0.646, and copper, 0.695 mJ/(mol K²), each with
  a bar of 0.02 that is OURS. `silver_within_error_bar`: π²R/(2T_F) with T_F = 63840 K is inside.
  `copper_outside_error_bar`: the free-electron value with T_F = 81600 K is not (the electrons there have a larger effective mass).
* `ten_electrons`, `counting`, `mean_energy`: the derivation steps. `copper`, `nucleus`: E_F³ = (ħ²/2m)³(3π²n)² between bounds.
* `heat_room`, `pressure`: worked numbers.
* `two_dim`, `one_dim`: the counting in lower dimensions. `free_path`: mean free path of copper from ρ = 1.68e-8 Ω m (given).
* `bulk_modulus`: (5/3)(2/5) = 2/3. `mass_ratios`: measured/free heat-capacity coefficients (handbook values, no bars quoted there).
-/

namespace WikiPhysics.FermiEnergyBasics

noncomputable section

theorem ten_electrons : (2 + 4 + 2 + 2 = 10) ∧ (2 * 2 + 4 * 5 + 2 * 8 + 2 * 10 = 60) := by constructor <;> norm_num

theorem counting (N V k : ℝ) (hV : V ≠ 0) (h : N = 2 * (1 / 8) * (4 * Real.pi / 3 * k ^ 3) * (V / Real.pi ^ 3)) :
    k ^ 3 = 3 * Real.pi ^ 2 * (N / V) := by
  have hp := Real.pi_ne_zero
  rw [h]; field_simp; try ring

/-- ∫E^{3/2} / ∫E^{1/2} = (2/5)E^{5/2} / ((2/3)E^{3/2}); with y = E^{1/2} this is (2/5)y⁵/((2/3)y³). -/
theorem mean_energy (y : ℝ) (hy : y ≠ 0) : (2 / 5 * y ^ 5) / (2 / 3 * y ^ 3) = 3 / 5 * y ^ 2 := by
  rw [div_eq_iff (by positivity)]; ring

def EF3 (m n : ℝ) : ℝ := ((h / (2 * 3.14159265)) ^ 2 / (2 * m)) ^ 3 * (3 * 3.14159265 ^ 2 * n) ^ 2

theorem copper : (7.03 * e) ^ 3 < EF3 9.10938e-31 8.49e28 ∧ EF3 9.10938e-31 8.49e28 < (7.05 * e) ^ 3 := by
  unfold EF3 h e; constructor <;> norm_num

theorem nucleus : (36.7e6 * e) ^ 3 < EF3 1.67493e-27 8e43 ∧ EF3 1.67493e-27 8e43 < (36.9e6 * e) ^ 3 := by
  unfold EF3 h e; constructor <;> norm_num

/-- Measured coefficients γ, mJ/(mol K²). -/
axiom gammaAg : ℝ
axiom gammaAg_bar : 0.626 ≤ gammaAg ∧ gammaAg ≤ 0.666
axiom gammaCu : ℝ
axiom gammaCu_bar : 0.675 ≤ gammaCu ∧ gammaCu ≤ 0.715

def gammaFree (TF : ℝ) : ℝ := 3.14159265 ^ 2 / 2 * R / TF * 1000

theorem silver_within_error_bar : 0.626 ≤ gammaFree 63840 ∧ gammaFree 63840 ≤ 0.666 ∧
    |gammaFree 63840 - gammaAg| ≤ 0.04 := by
  obtain ⟨h1, h2⟩ := gammaAg_bar
  have a : (0.626 : ℝ) ≤ gammaFree 63840 := by unfold gammaFree R kB NA; norm_num
  have b : gammaFree 63840 ≤ (0.666 : ℝ) := by unfold gammaFree R kB NA; norm_num
  refine ⟨a, b, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem copper_outside_error_bar : gammaFree 81600 < gammaCu - 0.1 := by
  obtain ⟨h1, _⟩ := gammaCu_bar
  have a : gammaFree 81600 < (0.51 : ℝ) := by unfold gammaFree R kB NA; norm_num
  linarith

theorem heat_room : (0.15 : ℝ) < gammaFree 81600 * 300 / 1000 ∧ gammaFree 81600 * 300 / 1000 < (0.152 : ℝ) := by
  unfold gammaFree R kB NA; constructor <;> norm_num

theorem pressure : (38e9 : ℝ) < 2 / 5 * 8.47e28 * (7.03 * e) ∧ 2 / 5 * 8.47e28 * (7.03 * e) < (38.3e9 : ℝ) := by
  unfold e; constructor <;> norm_num

theorem two_dim (N L k : ℝ) (hL : L ≠ 0) (h : N = 2 * (1 / 4) * (Real.pi * k ^ 2) * (L ^ 2 / Real.pi ^ 2)) :
    k ^ 2 = 2 * Real.pi * (N / L ^ 2) := by
  have hp := Real.pi_ne_zero
  rw [h]
  first | (field_simp; done) | (field_simp; ring)

theorem one_dim (N L k : ℝ) (hL : L ≠ 0) (h : N = 2 * (k * L / Real.pi)) : k = Real.pi * (N / L) / 2 := by
  have hp := Real.pi_ne_zero
  rw [h]
  first | (field_simp; done) | (field_simp; ring)

theorem bulk_modulus (n E : ℝ) : 5 / 3 * (2 / 5 * n * E) = 2 / 3 * n * E := by ring

theorem free_path : |(9.10938e-31 / (8.47e28 * 1.602177e-19 ^ 2 * 1.68e-8) * 1.57e6 : ℝ) - 39.2e-9| < 0.1e-9 := by
  rw [abs_lt]; constructor <;> norm_num

theorem mass_ratios : |(0.695 / 0.505 : ℝ) - 1.38| < 0.01 ∧ |(1.38 / 1.094 : ℝ) - 1.26| < 0.01 ∧ |(1.35 / 0.912 : ℝ) - 1.48| < 0.01 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end

end WikiPhysics.FermiEnergyBasics
