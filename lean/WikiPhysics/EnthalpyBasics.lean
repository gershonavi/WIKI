import Mathlib

/-!
# Enthalpy — אנתלפיה

* `heat_at_constant_pressure`: Q = ΔU + pΔV and constant p give Q = Δ(U + pV).
* `differential`: dU = T dS − p dV and dH = dU + p dV + V dp give dH = T dS + V dp.
* `ideal_gas_pressure_independent`: V − T·(nR/p) = 0 for V = nRT/p.
* `vaporisation_within_error_bar`: with the steam-table values h_fg = 2256.4 kJ/kg, p = 101.42 kPa, v_g = 1.6720 and
  v_l = 0.00104 m³/kg, h_fg − pΔv agrees with the tabulated u_fg (axiom: 2087.0 kJ/kg) within 0.5 kJ/kg. The bar is
  OURS (rounding of the tables); the table values are quoted from memory.
* `hess`, `methane`, `co_combustion`, `kirchhoff`, `ice_to_steam`, `turbine`, `nozzle`, `throttle`, `pump`,
  `entropy_of_vaporisation`: the worked examples, with standard tabulated enthalpies as plain numbers.
-/

namespace WikiPhysics.EnthalpyBasics

noncomputable section

theorem heat_at_constant_pressure (Q U₁ U₂ V₁ V₂ p : ℝ) (h : U₂ - U₁ = Q - p * (V₂ - V₁)) :
    Q = (U₂ + p * V₂) - (U₁ + p * V₁) := by linarith

theorem differential (dU dS dV dp dH T p V : ℝ) (h1 : dU = T * dS - p * dV)
    (h2 : dH = dU + p * dV + V * dp) : dH = T * dS + V * dp := by
  rw [h2, h1]; ring

theorem ideal_gas_pressure_independent (n R T p : ℝ) :
    n * R * T / p - T * (n * R / p) = 0 := by ring

/-- tabulated internal-energy change of vaporisation of water at 100 °C, kJ/kg -/
axiom u_fg : ℝ
axiom u_fg_bar : |u_fg - 2087.0| ≤ 0.2

theorem vaporisation_within_error_bar :
    |(2256.4 - 101.42 * (1.6720 - 0.00104)) - u_fg| ≤ 0.5 := by
  have h := abs_le.mp u_fg_bar
  have h1 : (2086.9 : ℝ) < 2256.4 - 101.42 * (1.6720 - 0.00104) := by norm_num
  have h2 : (2256.4 - 101.42 * (1.6720 - 0.00104) : ℝ) < 2087.0 := by norm_num
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem vaporisation_molar :
    (40.6 : ℝ) < 2256.4 * 0.018015 ∧ (2256.4 : ℝ) * 0.018015 < 40.7 ∧
      (3.05 : ℝ) < 169.5 * 0.018015 ∧ (169.5 : ℝ) * 0.018015 < 3.06 ∧
      (0.07 : ℝ) < 3.05 / 40.65 ∧ (3.05 : ℝ) / 40.65 < 0.08 := by norm_num

theorem hess : (-393.5 : ℝ) - (-283.0) = -110.5 := by norm_num

theorem methane : (-393.5 : ℝ) + 2 * (-285.8) - (-74.8) = -890.3 := by norm_num

theorem co_combustion :
    |(-566.0 : ℝ) + 1 * 0.008314 * 298 - (-563.5)| < 0.03 := by
  rw [abs_lt]; constructor <;> norm_num

theorem kirchhoff :
    (33.6 : ℝ) - 28.8 - 29.4 / 2 = -9.9 ∧ |(-241.8 : ℝ) - 0.0099 * 75 - (-242.5)| < 0.05 := by
  refine ⟨by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem ice_to_steam :
    (2.1 : ℝ) * 20 + 334 + 4.19 * 100 + 2256 + 2.0 * 20 = 3091 ∧
      (0.72 : ℝ) < 2256 / 3091 ∧ (2256 : ℝ) / 3091 < 0.735 := by norm_num

theorem turbine : (50 : ℝ) * (3230 - 2600) = 31500 := by norm_num

theorem nozzle : (448 : ℝ) < Real.sqrt (2 * 1005 * 100) ∧ Real.sqrt (2 * 1005 * 100) < 449 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem throttle (x : ℝ) (h : 28 * x + 230 * (1 - x) = 100) : x = 130 / 202 := by linarith

theorem pump : (0.001 : ℝ) * (101e5 - 1e5) = 10000 := by norm_num

theorem entropy_of_vaporisation : (108.9 : ℝ) < 40650 / 373.15 ∧ (40650 : ℝ) / 373.15 < 109 := by norm_num

end

end WikiPhysics.EnthalpyBasics
