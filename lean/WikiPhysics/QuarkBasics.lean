import WikiPhysics.Basic

/-!
# Quark — קווארק

* Experimental axiom: R = σ(hadrons)/σ(μμ) between about 2 and 3 GeV, 2.2 with a bar of 0.1 that is OURS.
  `three_colours_within_error_bar`: 3·(2/3)·(1 + 0.25/π) lies inside; `fewer_colours_excluded`: N_c = 1, 2 do not.
  α_s = 0.25 is a rounded input.
* `charges_unique`: 2q_u + q_d = 1 and q_u + 2q_d = 0 force 2/3 and −1/3. `hadron_charges`, `R_values`.
* `proton_mass`, `string_force`, `momentum`, `top_lifetime`, `ckm_row`, `resolution`: worked numbers.
-/

namespace WikiPhysics.QuarkBasics

noncomputable section

theorem charges_unique (u d : ℚ) (hp : 2 * u + d = 1) (hn : u + 2 * d = 0) : u = 2 / 3 ∧ d = -1 / 3 := by
  constructor <;> linarith

theorem hadron_charges : (2 / 3 + 1 / 3 : ℚ) = 1 ∧ (3 * (2 / 3) : ℚ) = 2 ∧ (2 / 3 - 1 / 3 - 1 / 3 : ℚ) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem R_values : (3 * (4 / 9 + 1 / 9 + 1 / 9) : ℚ) = 2 ∧ (3 * (4 / 9 + 1 / 9 + 1 / 9 + 4 / 9) : ℚ) = 10 / 3 ∧
    (3 * (4 / 9 + 1 / 9 + 1 / 9 + 4 / 9 + 1 / 9) : ℚ) = 11 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Measured R between about 2 and 3 GeV. -/
axiom Rlow : ℝ
/-- 2.2 ± 0.1 (our bar). -/
axiom Rlow_bar : 2.1 ≤ Rlow ∧ Rlow ≤ 2.3

def Rtheory (n : ℝ) : ℝ := n * (2 / 3) * (1 + 0.25 / Real.pi)

lemma corr : (1.07 : ℝ) < 1 + 0.25 / Real.pi ∧ 1 + 0.25 / Real.pi < (1.08 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  have a : (0.07 : ℝ) < 0.25 / Real.pi := by rw [lt_div_iff₀ hp]; norm_num at *; linarith
  have b : 0.25 / Real.pi < (0.08 : ℝ) := by rw [div_lt_iff₀ hp]; norm_num at *; linarith
  constructor <;> norm_num at * <;> linarith

theorem three_colours_within_error_bar : 2.1 ≤ Rtheory 3 ∧ Rtheory 3 ≤ 2.3 ∧ |Rtheory 3 - Rlow| ≤ 0.2 := by
  obtain ⟨h1, h2⟩ := corr
  obtain ⟨h3, h4⟩ := Rlow_bar
  have e1 : Rtheory 3 = 2 * (1 + 0.25 / Real.pi) := by unfold Rtheory; ring
  have a : (2.1 : ℝ) ≤ Rtheory 3 := by rw [e1]; linarith
  have b : Rtheory 3 ≤ (2.3 : ℝ) := by rw [e1]; linarith
  refine ⟨a, b, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem fewer_colours_excluded : Rtheory 1 < Rlow ∧ Rtheory 2 < Rlow := by
  obtain ⟨h1, h2⟩ := corr
  obtain ⟨h3, h4⟩ := Rlow_bar
  have e1 : Rtheory 1 = 2 / 3 * (1 + 0.25 / Real.pi) := by unfold Rtheory; ring
  have e2 : Rtheory 2 = 4 / 3 * (1 + 0.25 / Real.pi) := by unfold Rtheory; ring
  constructor
  · rw [e1]; linarith
  · rw [e2]; linarith

theorem proton_mass : (0.0096 : ℝ) < (2 * 2.16 + 4.70) / 938.3 ∧ (2 * 2.16 + 4.70) / 938.3 < (0.0097 : ℝ) := by
  constructor <;> norm_num

theorem string_force : (14.6 : ℝ) < 0.9 * 1.602e-10 / 1e-15 / 9.81 / 1000 ∧
    0.9 * 1.602e-10 / 1e-15 / 9.81 / 1000 < (14.8 : ℝ) := by constructor <;> norm_num

theorem momentum : (234 : ℝ) < 197.3 / 0.84 ∧ 197.3 / 0.84 < (235 : ℝ) := by constructor <;> norm_num

theorem top_lifetime : (4.6e-25 : ℝ) < 6.58e-25 / 1.42 ∧ 6.58e-25 / 1.42 < (3.3e-24 : ℝ) := by
  constructor <;> norm_num

theorem ckm_row : (0.998 : ℝ) < 0.9737 ^ 2 + 0.2243 ^ 2 + 0.0038 ^ 2 ∧
    0.9737 ^ 2 + 0.2243 ^ 2 + 0.0038 ^ 2 < (0.9985 : ℝ) := by constructor <;> norm_num

theorem resolution : (0.1973 / 20 : ℝ) < 0.01 := by norm_num

end

end WikiPhysics.QuarkBasics
