import WikiPhysics.Basic

/-!
# Waste heat (חום שיורי)

Exact statements:
* `minimum_waste`: energy conservation and non-decreasing entropy give `Q_c ≥ Q_h T_c/T_h` and `W ≤ Q_h (1 - T_c/T_h)`;
* `exergy_table`, `ventilation`, `combined_cycle`, `cogeneration`, `heat_pump`, `global_flux`: the worked numbers.

Data (axioms): US average tested heat rates for 2025, Btu/kWh, from table 8.2 of the EIA Electric Power Annual:
nuclear 10443, coal steam 10040, combined cycle 7535. They are statistical averages without a published error; the bar
`±0.5` is **ours** and expresses only the rounding of the printed number.
* `nuclear_efficiency`, `combined_efficiency`: the efficiencies that follow;
* `nuclear_below_carnot`: the nuclear value is below the Carnot limit for 563 K and 300 K (temperatures: typical values).
-/

namespace WikiPhysics.WasteHeat

noncomputable section

theorem minimum_waste (Qh Qc W Th Tc : ℝ) (hTh : 0 < Th) (hTc : 0 < Tc)
    (first : Qh = W + Qc) (second : Qh / Th ≤ Qc / Tc) :
    Qh * (Tc / Th) ≤ Qc ∧ W ≤ Qh * (1 - Tc / Th) := by
  have h : Qh * (Tc / Th) ≤ Qc := by
    have h1 : Qh / Th * Tc ≤ Qc := by
      rwa [← le_div_iff₀ hTc]
    calc Qh * (Tc / Th) = Qh / Th * Tc := by ring
      _ ≤ Qc := h1
  refine ⟨h, ?_⟩
  have : W = Qh - Qc := by linarith
  rw [this]
  nlinarith

theorem steam_300 : (0.51 : ℝ) < 293 / 573 ∧ (293 / 573 : ℝ) < (0.512 : ℝ) := by norm_num

/-! ## Heat rates -/

axiom hr_nuclear : ℝ
axiom hr_nuclear_bar : (pm 10443 0.5).mem hr_nuclear
axiom hr_coal : ℝ
axiom hr_coal_bar : (pm 10040 0.5).mem hr_coal
axiom hr_cc : ℝ
axiom hr_cc_bar : (pm 7535 0.5).mem hr_cc

/-- Btu per kWh -/
def btu : ℝ := 3412.14

theorem nuclear_efficiency : (0.326 : ℝ) < btu / hr_nuclear ∧ btu / hr_nuclear < (0.327 : ℝ) := by
  have h1 : (10443 - 0.5 : ℝ) ≤ hr_nuclear := hr_nuclear_bar.1
  have h2 : hr_nuclear ≤ (10443 + 0.5 : ℝ) := hr_nuclear_bar.2
  have hp : (0 : ℝ) < hr_nuclear := by linarith
  unfold btu
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem combined_efficiency : (0.452 : ℝ) < btu / hr_cc ∧ btu / hr_cc < (0.453 : ℝ) := by
  have h1 : (7535 - 0.5 : ℝ) ≤ hr_cc := hr_cc_bar.1
  have h2 : hr_cc ≤ (7535 + 0.5 : ℝ) := hr_cc_bar.2
  have hp : (0 : ℝ) < hr_cc := by linarith
  unfold btu
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem nuclear_below_carnot : btu / hr_nuclear < 1 - 300 / 563 := by
  have h := nuclear_efficiency.2
  have : (0.327 : ℝ) < 1 - 300 / 563 := by norm_num
  linarith

/-! ## Worked numbers -/

theorem exergy_table : (0.66 : ℝ) < 1 - 293.15 / 873.15 ∧ (0.62 : ℝ) < 1 - 293.15 / 773.15 ∧
    (0.19 : ℝ) < 1 - 293.15 / 363.15 ∧ (0.06 : ℝ) < 1 - 293.15 / 313.15 ∧ (0.03 : ℝ) < 1 - 293.15 / 303.15 := by
  norm_num

theorem ventilation : (200 / 3600 * 1.2 * 1005 * 20 : ℝ) = 1340 ∧ (1340 * (1 - 0.8) : ℝ) = 268 := by norm_num

theorem combined_cycle : (0.35 + 0.65 * 0.30 : ℝ) = 0.545 := by norm_num

theorem cogeneration : (155 : ℝ) < 100 + 50 / 0.9 ∧ (100 + 50 / 0.9 : ℝ) < (156 : ℝ) ∧
    (113 : ℝ) < 100 + 5 / 0.38 ∧ (100 + 5 / 0.38 : ℝ) < (113.2 : ℝ) := by norm_num

/-- a heat pump with COP 4 lifting 1 MW: `H = 4 W`, `H = 1 + W` -/
theorem heat_pump (H W : ℝ) (h1 : H = 4 * W) (h2 : H = 1 + W) : W = 1 / 3 ∧ H = 4 / 3 := by
  constructor <;> linarith

/-- W/m² -/
theorem global_flux : (0.037 : ℝ) < 1.68e17 / 8766 / 5.1e14 ∧ (1.68e17 / 8766 / 5.1e14 : ℝ) < (0.038 : ℝ) := by
  norm_num

/-- growth of 2 % per year: a factor of about 10 in 116 years -/
theorem growth : (9.9 : ℝ) < 1.02 ^ 116 ∧ (1.02 ^ 116 : ℝ) < (10 : ℝ) := by norm_num

end

end WikiPhysics.WasteHeat
