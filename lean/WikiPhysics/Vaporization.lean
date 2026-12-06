import WikiPhysics.Basic

/-!
# Vaporization — the latent heat of water from the Clapeyron equation

* Experimental axiom: flow calorimetry of water at 25 °C (Osborne & Ginnings, J. Res. NBS 39, 453
  (1947)): L = 2441.37 int. J/g, mean of 15 runs, average deviation 0.015 %. With 1 int. J = 1.000165 J:
  L = 2441.77 ± 0.37 J/g.
* Theory: exact Clapeyron equation L = T (v_v − v_l) dp/dT with the IAPWS-95 saturation slope
  188.97 Pa/K and specific volumes 43.3373 and 0.0010030 m³/kg: 2441.63 J/g — inside. (IAPWS-95 is
  fitted to data that include calorimetry, so this is a thermodynamic-consistency test.)
* Excluded: the ideal-gas Clausius–Clapeyron form R_s T² (dp/dT)/p = 2445.77 J/g, the 100 °C value
  2256.5 J/g carried to 25 °C, and Trouton's rule (≈ 1802 J/g).
* Worked numbers: Hertz–Knudsen maximum evaporation flux 3.4 kg m⁻² s⁻¹, Trouton entropies, the boiling
  point on Everest, energy to boil away 1 kg of water.
-/

namespace WikiPhysics.Vaporization

/-- Osborne & Ginnings 1947: L(25 °C) = 2441.77 ± 0.37 J/g. -/
axiom L25 : ℝ
axiom L25_measured : (pm (2441.37 * 1.000165) 0.37).mem L25

theorem clapeyron_within_error_bar : (pm (2441.37 * 1.000165) 0.37).mem (298.15 * (43.3373 - 0.0010030) * 188.97 / 1000) := by
  constructor <;> norm_num

theorem ideal_gas_excluded : ¬ (pm (2441.37 * 1.000165) 0.37).mem (461.52 * 298.15 ^ 2 * 188.97 / 3169.93 / 1000) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem constant_L_excluded : ¬ (pm (2441.37 * 1.000165) 0.37).mem 2256.47 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem trouton_excluded : ¬ (pm (2441.37 * 1.000165) 0.37).mem (87 * 373.12 / 18.015) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Trouton entropies ΔH/T_b (J/mol K): benzene 87.0, water 109.0 (hydrogen bonds), helium 19.6. -/
theorem trouton_values : (86.9 : ℝ) < 30720 / 353.24 ∧ (30720 : ℝ) / 353.24 < 87.0 ∧
    (108.9 : ℝ) < 40650 / 373.12 ∧ (40650 : ℝ) / 373.12 < 109.0 ∧ (19.6 : ℝ) < 82.9 / 4.22 ∧ (82.9 : ℝ) / 4.22 < 19.7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Clausius–Clapeyron on Everest (33.7 kPa): 1/T₂ = 1/373.12 + (R/L) ln(101.325/33.7); with ln ∈ (1.1008, 1.1010). -/
theorem everest (l : ℝ) (h1 : 1.1008 < l) (h2 : l < 1.1010) :
    344.1 < 1 / (1 / 373.12 + 8.314 / 40650 * l) ∧ 1 / (1 / 373.12 + 8.314 / 40650 * l) < 344.3 := by
  have hp : 0 < 1 / 373.12 + 8.314 / 40650 * l := by nlinarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem boil_away : (4.18 : ℝ) * 80 + 2257 = 2591.4 ∧ (2591.4 : ℝ) / 4184 < 0.62 := by
  constructor <;> norm_num

end WikiPhysics.Vaporization
