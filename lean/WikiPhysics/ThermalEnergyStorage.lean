import WikiPhysics.Basic

/-!
# Thermal energy storage — the latent heat of ice from Clausius–Clapeyron, and worked numbers

* Experimental axiom: latent heat of fusion of ice by calorimetry, Dickinson & Osborne,
  Bull. Bur. Stand. 12, 49 (1915), Table 10: three samples 333.14, 332.34, 333.59 J/g; the interval is
  the published sample range [332.34, 333.59] J/g.
* Theory: Clausius–Clapeyron, L = T (v_water − v_ice) dp/dT at 273.15 K, with ρ = 999.84 and 916.72 kg/m³
  and the IAPWS-2011 melting-curve slope dp/dT = −13.4579 MPa/K (fitted to melting pressures, not to
  calorimetry): L = 333.37 J/g — inside.
* Excluded: Richards' rule ΔS = R (126 J/g) and a model with no volume change (0).
* Worked numbers: Mustikkamaa cavern ΔT, molten-salt mass for 400 MWh(e), Ca(OH)₂ turnover temperature,
  silicon latent heat per kg, ice storage per tonne.
-/

namespace WikiPhysics.ThermalEnergyStorage

/-- Dickinson & Osborne 1915: L(ice) ∈ [332.34, 333.59] J/g (sample range). -/
axiom L_ice : ℝ
axiom L_ice_measured : (⟨332.34, 333.59⟩ : Bar).mem L_ice

noncomputable def clapeyron : ℝ := 273.15 * (1 / 916.72 - 1 / 999.84) * 13.4579e6 / 1000

theorem clapeyron_within_error_bar : (⟨332.34, 333.59⟩ : Bar).mem clapeyron := by
  unfold clapeyron; constructor <;> norm_num

theorem clapeyron_value : 333.3 < clapeyron ∧ clapeyron < 333.4 := by
  unfold clapeyron; constructor <;> norm_num

theorem richards_rule_excluded : ¬ (⟨332.34, 333.59⟩ : Bar).mem (R * 273.15 / 0.018015 / 1000) := by
  unfold R kB NA; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem no_volume_change_excluded : ¬ (⟨332.34, 333.59⟩ : Bar).mem (273.15 * 0 * 13.4579e6 / 1000) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem mustikkamaa : 38.4 < 11.6e9 * 3600 / (2.6e5 * 4.18e6 : ℝ) ∧ 11.6e9 * 3600 / (2.6e5 * 4.18e6 : ℝ) < 38.5 := by
  constructor <;> norm_num

theorem molten_salt_mass : 8.63e6 < 1.44e12 / 0.4 / (1500 * 278 : ℝ) ∧ 1.44e12 / 0.4 / (1500 * 278 : ℝ) < 8.64e6 := by
  constructor <;> norm_num

theorem calcium_hydroxide_turnover : 756 < (108500 : ℝ) / 143.5 ∧ (108500 : ℝ) / 143.5 < 756.2 ∧
    (-985.2 : ℝ) = -634.9 - 241.8 - 108.5 ∧ (143.5 : ℝ) = 38.1 + 188.8 - 83.4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem silicon_per_kg : 1.787e6 < (50.21e3 : ℝ) / 0.0280855 ∧ (50.21e3 : ℝ) / 0.0280855 < 1.788e6 := by
  constructor <;> norm_num

theorem ice_tonne_kWh : 92.7 < (334 : ℝ) / 3.6 ∧ (334 : ℝ) / 3.6 < 92.8 := by
  constructor <;> norm_num

end WikiPhysics.ThermalEnergyStorage
