import WikiPhysics.Basic

/-!
# Solar cell efficiency — worked numbers

* Carnot limit sun (6000 K) → earth (300 K): 95 %;
* efficiency from the I–V parameters, η = V_oc J_sc FF / P_in, for the Kaneka heterojunction
  back-contact silicon cell (Green et al., efficiency tables v52), against its certified efficiency;
* the "V_oc × I_sc" rating (FF = 1) is excluded;
* temperature coefficient −0.45 %/°C: 400 W at 25 °C → 364 W at 45 °C;
* annual yield: 20 % × 2000 kWh/m² = 400 kWh; 1000 W/m² for 2.74 h a day ≈ 1000 kWh/m²/yr;
* photon flux behind J_sc = 42.65 mA/cm².
-/

namespace WikiPhysics.SolarCellEfficiency

/-- Carnot: 1 − 300/6000 = 0.95. -/
theorem carnot_sun : (1 : ℝ) - 300 / 6000 = 0.95 := by norm_num

/-- Efficiency in percent from V_oc (V), J_sc (mA/cm²) and FF under 100 mW/cm². -/
noncomputable def eta (voc jsc ff : ℝ) : ℝ := voc * jsc * ff / 100 * 100

/-- Kaneka (AIST, March 2017): V_oc = 0.738 V, J_sc = 42.65 mA/cm², FF = 0.849. -/
noncomputable def etaKaneka : ℝ := eta 0.738 42.65 0.849

theorem etaKaneka_value : (26.72 : ℝ) < etaKaneka ∧ etaKaneka < 26.73 := by
  unfold etaKaneka eta; constructor <;> norm_num

/-- Certified efficiency: 26.7 ± 0.5 % (Green et al., Prog. Photovolt. 2018, table 1). -/
axiom etaCertified : ℝ
axiom etaCertified_measured : (pm 26.7 0.5).mem etaCertified

theorem iv_within_error_bar : (pm 26.7 0.5).mem etaKaneka := by
  unfold etaKaneka eta; constructor <;> norm_num

/-- Rating the cell by V_oc × J_sc alone (FF = 1) gives 31.5 %: excluded. -/
theorem vocisc_rating_excluded : ¬ (pm 26.7 0.5).mem (eta 0.738 42.65 1) := by
  unfold eta; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Temperature: 400 W × (1 − 0.0045 × 20) = 364 W. -/
theorem hot_module : (400 : ℝ) * (1 - 0.0045 * (45 - 25)) = 364 := by norm_num

/-- 1 kW/m² × 2.74 h × 365 ∈ (1000, 1001) kWh/m², and 20 % of it ∈ (200, 200.2) kWh. -/
theorem stc_hours : (1000 : ℝ) < 2.74 * 365 ∧ (2.74 : ℝ) * 365 < 1001 ∧
    (200 : ℝ) < 0.2 * (2.74 * 365) ∧ (0.2 : ℝ) * (2.74 * 365) < 200.2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Colorado (2000 kWh/m²/yr) vs Michigan (1400): 400 vs 280 kWh for a 20 % square metre. -/
theorem yields : (0.2 : ℝ) * 2000 = 400 ∧ (0.2 : ℝ) * 1400 = 280 := by
  constructor <;> norm_num

/-- J_sc / e: 42.65 mA/cm² ↔ (2.66, 2.67) × 10¹⁷ electrons per cm² per second. -/
theorem photon_flux : (2.66e17 : ℝ) < 42.65e-3 / e ∧ 42.65e-3 / e < (2.67e17 : ℝ) := by
  unfold e; constructor <;> norm_num

/-- A module with twice the efficiency needs half the area: 230 W at 8 % vs 16 % (1000 W/m²). -/
theorem area_ratio : (230 : ℝ) / (0.08 * 1000) = 2 * (230 / (0.16 * 1000)) := by norm_num

end WikiPhysics.SolarCellEfficiency
