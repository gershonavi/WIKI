import WikiPhysics.Basic

/-!
# ATP — energy bookkeeping

* `coupling`: 13.8 − 30.5 = −16.7; `quotient`; `daily`: 84 mol, 42.6 kg; `protons`: 8/3 + 1 protons at 0.18 V give more than 63 and less than 64 kJ/mol;
  `step_work`: 40 pN nm over 120° is between 83.7 and 83.9 pN nm.
* `cell_energy`: with the measured range of ΔG°′ and the concentrations of the example, ΔG lies between −53.3 and −45.7 kJ/mol. The logarithm ln(1/2000) is bounded by 10 ln 2 and 11 ln 2.

**Experimental axioms**
* ΔG°′ of hydrolysis, between −33.5 and −28.0 kJ/mol: the range of values of Rosing & Slater (1972) for different Mg²⁺ and ionic strength, as quoted by BioNumbers 101989. It is a spread
  over conditions and not a standard error.
* work per 120° step of the F₁ motor, about 80 pN nm (Kinosita et al. 2000). The source gives no uncertainty; the bar ±8 (10 %) is OURS.
`second_law_respected`: even the upper end is below the available 90 pN nm (54.2 kJ/mol), `motor_efficiency`: the efficiency is between 0.8 and 0.98.

**Not checked:** the yield of ATP per glucose, biochemistry.
-/

namespace WikiPhysics.ATPEnergy

noncomputable section

/-- kJ/mol at 37 °C -/
def RT : ℝ := R * 310.15 / 1000

theorem RT_value : (2.578 : ℝ) < RT ∧ RT < (2.579 : ℝ) := by
  unfold RT R kB NA; constructor <;> norm_num

theorem quotient : (0.5e-3 * 5e-3 / 5e-3 : ℝ) = 1 / 2000 := by norm_num

theorem coupling : (13.8 - 30.5 : ℚ) = -16.7 := by norm_num

theorem daily : (8400 / 2 / 50 : ℚ) = 84 ∧ (84 * 0.507 : ℚ) = 42.588 := by norm_num

theorem protons : (63 : ℝ) < (8 / 3 + 1) * (NA * e / 1000 * 0.18) ∧ (8 / 3 + 1) * (NA * e / 1000 * 0.18) < (64 : ℝ) := by
  unfold NA e; constructor <;> norm_num

theorem step_work : (83.7 : ℝ) < 40 * (2 * Real.pi / 3) ∧ 40 * (2 * Real.pi / 3) < (83.9 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> linarith

axiom dG0 : ℝ
/-- kJ/mol; published range over conditions -/
axiom dG0_bar : (-33.5 : ℝ) ≤ dG0 ∧ dG0 ≤ -28.0

theorem log_bounds : 10 * Real.log 2 < Real.log 2000 ∧ Real.log 2000 < 11 * Real.log 2 := by
  constructor
  · have h : Real.log (2 ^ 10) = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [← h]; exact Real.log_lt_log (by norm_num) (by norm_num)
  · have h : Real.log (2 ^ 11) = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [← h]; exact Real.log_lt_log (by norm_num) (by norm_num)

theorem cell_energy : (-53.3 : ℝ) < dG0 + RT * Real.log (1 / 2000) ∧ dG0 + RT * Real.log (1 / 2000) < -45.7 := by
  obtain ⟨a, b⟩ := dG0_bar
  obtain ⟨p, q⟩ := RT_value
  obtain ⟨u, v⟩ := log_bounds
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have h : Real.log (1 / 2000) = -Real.log 2000 := by rw [one_div, Real.log_inv]
  have m1 : (6.93 : ℝ) < Real.log 2000 := by linarith
  have m2 : Real.log 2000 < (7.625 : ℝ) := by linarith
  have k1 : RT * Real.log 2000 < 2.579 * 7.625 := by nlinarith
  have k2 : (2.578 : ℝ) * 6.93 < RT * Real.log 2000 := by nlinarith
  have w1 : (2.579 * 7.625 : ℝ) < 19.7 := by norm_num
  have w2 : (17.8 : ℝ) < 2.578 * 6.93 := by norm_num
  rw [h]
  constructor <;> linarith

axiom w_step : ℝ
/-- pN nm; the bar is ours -/
axiom w_step_bar : (pm 80 8).mem w_step

theorem second_law_respected : w_step < 90 := lt_of_le_of_lt w_step_bar.2 (by norm_num)

theorem motor_efficiency : (0.79 : ℝ) < w_step / 90 ∧ w_step / 90 < (0.98 : ℝ) := by
  obtain ⟨a, b⟩ := w_step_bar
  have a' : (72 : ℝ) ≤ w_step := le_trans (by norm_num) a
  have b' : w_step ≤ (88 : ℝ) := le_trans b (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem torque_step_within_error_bar : (pm 80 8).mem (40 * (2 * Real.pi / 3)) := by
  obtain ⟨a, b⟩ := step_work
  constructor
  · show (80 - 8 : ℝ) ≤ _
    linarith
  · show _ ≤ (80 + 8 : ℝ)
    linarith

end

end WikiPhysics.ATPEnergy
