import WikiPhysics.Basic

/-!
# Hydrocarbon — פחמימן

* Experimental axiom: the heat of combustion of methane (water as vapour), 802 kJ/mol, with a 2 % bar that is OURS.
  `methane_within_error_bar`: the bond-energy sum falls inside it.
* `hydrogens`: 4n − 2(n−1) = 2n + 2. `unsat_*`: degree of unsaturation of ethylene, benzene and naphthalene.
* `oxygen_balance`: C_xH_y + (x + y/4) O₂ conserves oxygen atoms for all x, y.
* `air_fuel`, `methane_mix`, `octane_bonds`, `co2_*`, `litre`, `resonance`: the worked numbers.
* Not checked: isomer counts and boiling points (literature data).
-/

namespace WikiPhysics.HydrocarbonChem

noncomputable section

theorem hydrogens (n : ℕ) (h : 1 ≤ n) : 4 * n - 2 * (n - 1) = 2 * n + 2 := by omega

def D (x y : ℚ) : ℚ := (2 * x + 2 - y) / 2

theorem unsat_ethylene : D 2 4 = 1 := by unfold D; norm_num
theorem unsat_benzene : D 6 6 = 4 := by unfold D; norm_num
theorem unsat_naphthalene : D 10 8 = 7 := by unfold D; norm_num

theorem oxygen_balance (x y : ℚ) : 2 * (x + y / 4) = 2 * x + y / 2 := by ring

/-- Measured heat of combustion of methane, kJ/mol (water vapour as product). -/
axiom Hmethane : ℝ
/-- 802 kJ/mol with a bar of 2 %, which is ours. -/
axiom Hmethane_bar : 786 ≤ Hmethane ∧ Hmethane ≤ 818

def bondsMethane : ℝ := (2 * 799 + 4 * 463) - (4 * 413 + 2 * 498)

theorem bondsMethane_eq : bondsMethane = 802 := by unfold bondsMethane; norm_num

theorem methane_within_error_bar : 786 ≤ bondsMethane ∧ bondsMethane ≤ 818 ∧ |bondsMethane - Hmethane| ≤ 16 := by
  obtain ⟨h1, h2⟩ := Hmethane_bar
  rw [bondsMethane_eq]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem octane_bonds : ((16 * 799 + 18 * 463) - (7 * 347 + 18 * 413 + 12.5 * 498) : ℝ) = 5030 := by norm_num

theorem air_fuel : (15.1 : ℝ) < 12.5 * 32 / 0.231 / 114.2 ∧ 12.5 * 32 / 0.231 / 114.2 < (15.2 : ℝ) := by
  constructor <;> norm_num

theorem methane_mix : (0.094 : ℝ) < 1 / (1 + 2 / 0.2095) ∧ 1 / (1 + 2 / 0.2095) < (0.095 : ℝ) := by
  constructor <;> norm_num

theorem co2_methane : (54.8 : ℝ) < 44.01 / 0.802 ∧ 44.01 / 0.802 < (54.9 : ℝ) := by constructor <;> norm_num
theorem co2_octane : (69.4 : ℝ) < 8 * 44.01 / 5.07 ∧ 8 * 44.01 / 5.07 < (69.5 : ℝ) := by constructor <;> norm_num
theorem co2_carbon : (111 : ℝ) < 44.01 / 0.394 ∧ 44.01 / 0.394 < (112 : ℝ) := by constructor <;> norm_num

theorem litre : (2.27 : ℝ) < 0.74 * (8 * 12.01 / 114.2) * (44.01 / 12.01) ∧
    0.74 * (8 * 12.01 / 114.2) * (44.01 / 12.01) < (2.29 : ℝ) := by constructor <;> norm_num

theorem resonance : (3 * 120 - 208 : ℝ) = 152 := by norm_num

end

end WikiPhysics.HydrocarbonChem
