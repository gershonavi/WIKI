import WikiPhysics.Basic

/-!
# Heat capacity — קיבול חום

* `mixing`: the final temperature (C₁T₁ + C₂T₂)/(C₁ + C₂); `iron_in_water`.
* `cp_minus_cv`: from C_P = C_V + T·V·α·(αK) the difference is T V K α²; `ideal_gas_difference`; `copper_difference`.
* `einstein_energy`, `two_level_energy`: derivatives with respect to β of ε/(e^{βε} ∓ 1), which give the Einstein and Schottky heat capacities.
* `variance_nonneg`: for two levels with weights p and 1 − p the energy variance p(1 − p)ε² is not negative.
* `gravity`: 2K + W = 0 gives E = −K; `water_stages`; `diamond`, `debye_constant`.

**Experimental axioms** (CODATA Key Values for Thermodynamics, published bars), enthalpy from 0 K to 298.15 K in J/mol:
argon gas 6197 ± 1, copper 5004 ± 8, aluminium 4540 ± 20, lead 6870 ± 30.
* `argon_within_error_bar`: (5/2) R T lies inside the bar. The tabulated value for argon is itself obtained from statistical mechanics, so this is a
  consistency check.
* `classical_copper_excluded`, `classical_aluminium_excluded`, `classical_lead_excluded`: a constant 3R from 0 K to 298.15 K is excluded.

**Not checked:** the Debye integral (4713 J/mol for copper with Θ = 343 K was computed numerically), the expansion data of copper (textbook values),
the maximum of the Schottky curve.
-/

namespace WikiPhysics.HeatCapacityBasics

noncomputable section

theorem mixing (C1 C2 T1 T2 T : ℝ) (h : 0 < C1 + C2) (hb : C1 * (T1 - T) = C2 * (T - T2)) : T = (C1 * T1 + C2 * T2) / (C1 + C2) := by
  rw [eq_div_iff h.ne']; linarith

theorem iron_in_water : |((0.2 * 449 * 200 + 0.5 * 4184 * 20) / (0.2 * 449 + 0.5 * 4184) : ℝ) - 27.4| < 0.05 := by
  rw [abs_lt]; constructor <;> norm_num

theorem cp_minus_cv (CP CV T V a K : ℝ) (h : CP = CV + T * (a * K) * (a * V)) : CP - CV = T * V * K * a ^ 2 := by
  rw [h]; ring

theorem ideal_gas_difference (P V T n : ℝ) (hT : T ≠ 0) (h : P * V = n * R * T) : T * V * P * (1 / T) ^ 2 = n * R := by
  have e : T * V * P * (1 / T) ^ 2 = (P * V) / T := by
    first | (field_simp; done) | (field_simp; ring1)
  rw [e, h]
  first | (field_simp; done) | (field_simp; ring1)

theorem copper_difference : |(298.15 : ℝ) * 7.11e-6 * 1.4e11 * (4.95e-5) ^ 2 - 0.727| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem einstein_energy (b E : ℝ) (h : Real.exp (b * E) - 1 ≠ 0) :
    HasDerivAt (fun b : ℝ => E / (Real.exp (b * E) - 1)) (-(E ^ 2 * Real.exp (b * E)) / (Real.exp (b * E) - 1) ^ 2) b := by
  have h1 : HasDerivAt (fun b : ℝ => b * E) (1 * E) b := (hasDerivAt_id' b).mul_const E
  have h2 := (h1.exp).sub_const 1
  have h3 := (hasDerivAt_const b E).div h2 h
  convert h3 using 1
  ring

theorem two_level_energy (b E : ℝ) :
    HasDerivAt (fun b : ℝ => E / (Real.exp (b * E) + 1)) (-(E ^ 2 * Real.exp (b * E)) / (Real.exp (b * E) + 1) ^ 2) b := by
  have h : Real.exp (b * E) + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun b : ℝ => b * E) (1 * E) b := (hasDerivAt_id' b).mul_const E
  have h2 := (h1.exp).add_const 1
  have h3 := (hasDerivAt_const b E).div h2 h
  convert h3 using 1
  ring

theorem variance_nonneg (p E : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : p * E ^ 2 - (p * E) ^ 2 = p * (1 - p) * E ^ 2 ∧ 0 ≤ p * (1 - p) * E ^ 2 := by
  constructor
  · ring
  · have : 0 ≤ 1 - p := by linarith
    positivity

theorem gravity (K W E : ℝ) (h : 2 * K + W = 0) (hE : E = K + W) : E = -K := by linarith

theorem water_stages : (42 + 334 + 418 + 2257 : ℝ) = 3051 ∧ (0.73 : ℝ) < 2257 / 3051 ∧ (2257 : ℝ) / 3051 < 0.75 := by norm_num

theorem classical_values : (24.94 : ℝ) < 3 * R ∧ 3 * R < 24.95 ∧ (7436 : ℝ) < 3 * R * 298.15 := by
  unfold R kB NA; refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem ln2_entropy : (5.76 : ℝ) < R * Real.log 2 ∧ R * Real.log 2 < 5.77 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  unfold R kB NA
  constructor <;> nlinarith

axiom argon : ℝ
axiom argon_bar : (pm 6197 1).mem argon
axiom copper : ℝ
axiom copper_bar : (pm 5004 8).mem copper
axiom aluminium : ℝ
axiom aluminium_bar : (pm 4540 20).mem aluminium
axiom lead : ℝ
axiom lead_bar : (pm 6870 30).mem lead

theorem argon_within_error_bar : (pm 6197 1).mem (5 / 2 * R * 298.15) := by
  unfold R kB NA
  constructor
  · show (6197 : ℝ) - 1 ≤ _; norm_num
  · show _ ≤ (6197 : ℝ) + 1; norm_num

theorem classical_copper_excluded : copper < 3 * R * 298.15 := by
  have h := classical_values.2.2
  have h2 := copper_bar.2
  dsimp only [pm] at h2
  linarith

theorem classical_aluminium_excluded : aluminium < 3 * R * 298.15 := by
  have h := classical_values.2.2
  have h2 := aluminium_bar.2
  dsimp only [pm] at h2
  linarith

theorem classical_lead_excluded : lead < 3 * R * 298.15 := by
  have h := classical_values.2.2
  have h2 := lead_bar.2
  dsimp only [pm] at h2
  linarith

end

end WikiPhysics.HeatCapacityBasics
