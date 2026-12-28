import WikiPhysics.Basic

/-!
# Hydrogen bond — קשר מימן

**Experimental axioms** (published uncertainties):
* `S0`: residual entropy of ice, 0.82 ± 0.05 cal/(mol K) (Giauque & Stout 1936);
* `D0`: dissociation energy of the water dimer, 1105 ± 10 cm⁻¹ (Reisler group).

* `pauling_within_error_bar`: R ln(3/2) lies inside; `ordered_ice_outside_error_bar`: the value 0 of a perfectly ordered crystal is excluded.
* `ice_count`: 4·(6/16) = 3/2 and C(4,2) = 6.
* `dimer_in_kJ`: D0 is between 13.09 and 13.35 kJ/mol; `dipole_model`: two point dipoles at 2.98 Å give 15.6–15.8 kJ/mol, more than D0.
* `ice_density`: the tetrahedral lattice with nearest distance 2.76 Å gives 0.92 g/cm³; `lattice_step`: the algebra behind it.
* `tip3p_sum`, `spring`, `dna_bonds`: arithmetic of the examples.

**Not checked:** the parameters of the TIP3P model, the zero-point energy, the lifetime estimate, the biological statements.
-/

namespace WikiPhysics.HydrogenBondMain

noncomputable section

axiom S0 : ℝ
/-- cal/(mol K) -/
axiom S0_bar : (pm 0.82 0.05).mem S0
axiom D0 : ℝ
/-- cm⁻¹ -/
axiom D0_bar : (pm 1105 10).mem D0

theorem ice_count : (4 : ℚ) * (6 / 16) = 3 / 2 ∧ Nat.choose 4 2 = 6 := by
  constructor
  · norm_num
  · decide

theorem log_three_halves : (0.404 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.408 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor
  · have : Real.log ((2 : ℝ) ^ 7) < Real.log ((3 / 2 : ℝ) ^ 12) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  · have : Real.log ((3 / 2 : ℝ) ^ 17) < Real.log ((2 : ℝ) ^ 10) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith

/-- R in cal/(mol K), 1 cal = 4.184 J -/
def pauling : ℝ := R / 4.184 * Real.log (3 / 2)

theorem gas_constant_cal : (1.987 : ℝ) < R / 4.184 ∧ R / 4.184 < 1.988 := by
  unfold R kB NA; constructor <;> norm_num

theorem pauling_within_error_bar : (pm 0.82 0.05).mem pauling := by
  obtain ⟨a, b⟩ := log_three_halves
  obtain ⟨c1, c2⟩ := gas_constant_cal
  unfold pauling
  constructor
  · show (0.82 : ℝ) - 0.05 ≤ _
    nlinarith
  · show _ ≤ (0.82 : ℝ) + 0.05
    nlinarith

theorem ordered_ice_outside_error_bar : ¬ (pm 0.82 0.05).mem 0 := by
  rintro ⟨a, _⟩
  have a' : (0.82 : ℝ) - 0.05 ≤ 0 := a
  norm_num at a'

/-- 1 cm⁻¹ per molecule in kJ/mol: 100 h c N_A / 1000 -/
theorem dimer_in_kJ : (13.09 : ℝ) < D0 * (100 * h * c * NA / 1000) ∧ D0 * (100 * h * c * NA / 1000) < 13.35 := by
  have a : (1105 : ℝ) - 10 ≤ D0 := D0_bar.1
  have b : D0 ≤ (1105 : ℝ) + 10 := D0_bar.2
  have k1 : (0.01196 : ℝ) < 100 * h * c * NA / 1000 := by unfold h c NA; norm_num
  have k2 : 100 * h * c * NA / 1000 < (0.01197 : ℝ) := by unfold h c NA; norm_num
  constructor <;> nlinarith

/-- energy of two collinear point dipoles in kJ/mol -/
def dipole : ℝ := 2 * 8.98755e9 * (1.855 * 3.33564e-30) ^ 2 / (2.976e-10) ^ 3 * 6.02214e23 / 1000

theorem dipole_model : (15.6 : ℝ) < dipole ∧ dipole < 15.8 := by
  unfold dipole; constructor <;> norm_num

theorem dipole_exceeds_measured : D0 * (100 * h * c * NA / 1000) < dipole := by
  linarith [dimer_in_kJ.2, dipole_model.1]

/-- a = 4d/√3: 8/a³ = 3√3/(8 d³), with s = √3 -/
theorem lattice_step (d s : ℝ) (hd : d ≠ 0) (hs : s ≠ 0) (h3 : s ^ 2 = 3) : 8 / (4 * d / s) ^ 3 = 3 * s / (8 * d ^ 3) := by
  have h4 : s ^ 3 = 3 * s := by rw [pow_succ, h3]
  rw [div_pow, h4]
  field_simp
  ring

theorem ice_density : ∀ s : ℝ, 1.73205 < s → s < 1.73206 →
    |3 * s / 8 * (18.015 * 1.66054e-24) / (2.76e-8) ^ 3 - 0.924| < 0.001 := by
  intro s h1 h2
  have key : 3 * s / 8 * (18.015 * 1.66054e-24) / (2.76e-8) ^ 3 = s * (3 / 8 * (18.015 * 1.66054e-24) / (2.76e-8) ^ 3) := by ring
  have c1 : (0.5335 : ℝ) < 3 / 8 * (18.015 * 1.66054e-24) / (2.76e-8) ^ 3 := by norm_num
  have c2 : 3 / 8 * (18.015 * 1.66054e-24) / (2.76e-8) ^ 3 < (0.5337 : ℝ) := by norm_num
  rw [key, abs_lt]
  constructor <;> nlinarith

theorem tip3p_sum : |(351.4 - 269.5 - 2 * 150.4 + 2 * 104.6 - 154.4 + 2 * 65.5 + 7.3 : ℝ) + 25.8| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem spring : |(3400 / 3707 : ℝ) ^ 2 - 0.841| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem dna_bonds : 10 * 2 + 10 * 3 = 50 ∧ 10 * 2 + 10 * 4 = 60 := by norm_num

end

end WikiPhysics.HydrogenBondMain
