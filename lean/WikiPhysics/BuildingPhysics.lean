import WikiPhysics.Basic

/-!
# Building engineering physics (פיזיקה של הנדסת מבנים)

**No experimental axiom.** The article's numbers are design calculations for an example wall
and room with textbook material constants (conductivities, absorption coefficients); they
are not compared with a measurement. Exact checks:
* thermal resistances in series: the heat flux through every layer is the same and the
  temperature drops add up to `T_i − T_o`;
* the example wall (`R_si = 0.13`, plaster, brick, 100 mm mineral wool, brick, `R_se = 0.04`)
  has `3.31 < R < 3.32 m²K/W`, so `0.30 < U < 0.31 W/m²K`, and loses 600–605 W through
  100 m² at a 20 K difference; the solid brick wall loses 4350 W (exactly `2000/R₀`);
* inner surface temperature `T_s = T_i − (R_si/R)(T_i − T_o)`: for a thermal bridge
  (`R = 0.25`) at −10 °C outside it is 4.4 °C (below the 9.3 °C dew point);
* ventilation loss `ρ c_p n V / 3600 = 41.875 W/K` for 0.5 air changes per hour in 250 m³;
* Sabine: the energy decays as `e^{−cAt/4V}`; a 60 dB drop (`10⁻⁶`) needs
  `T = 4V log(10⁶)/(cA) = 24 V log 10/(cA)`; for 240 m³ and `A = 26.8 m²` with the constant
  0.161, `1.44 < T < 1.45 s`;
* mass law: doubling the surface mass adds exactly `20 log₁₀ 2` dB.
-/

namespace WikiPhysics.BuildingPhysics

open Real

theorem series_drops (q R1 R2 R3 : ℝ) :
    q * R1 + q * R2 + q * R3 = q * (R1 + R2 + R3) := by ring

noncomputable def Rwall : ℝ := 0.13 + 0.015 / 0.5 + 0.1 / 0.77 + 0.1 / 0.035 + 0.1 / 0.77 + 0.04

theorem Rwall_bounds : (3.31:ℝ) < Rwall ∧ Rwall < 3.32 := by
  unfold Rwall; constructor <;> norm_num

theorem Uwall_bounds : (0.30:ℝ) < 1 / Rwall ∧ 1 / Rwall < 0.31 := by
  have h := Rwall_bounds
  have hp : 0 < Rwall := by linarith [h.1]
  constructor
  · rw [lt_div_iff₀ hp]; linarith [h.2]
  · rw [div_lt_iff₀ hp]; linarith [h.1]

theorem heat_loss_wall : (600:ℝ) < 100 * 20 / Rwall ∧ 100 * 20 / Rwall < 605 := by
  have h := Rwall_bounds
  have hp : 0 < Rwall := by linarith [h.1]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith [h.2]
  · rw [div_lt_iff₀ hp]; nlinarith [h.1]

noncomputable def Rbare : ℝ := 0.13 + 0.015 / 0.5 + 0.2 / 0.77 + 0.04

theorem heat_loss_bare : (4350:ℝ) < 100 * 20 / Rbare ∧ 100 * 20 / Rbare < 4351 := by
  unfold Rbare; constructor <;> norm_num

theorem surface_temperature (Ti To Rsi R : ℝ) (hR : R ≠ 0) :
    Ti - (Ti - To) / R * Rsi = Ti - Rsi / R * (Ti - To) := by
  field_simp

theorem thermal_bridge : (20:ℝ) - 0.13 / 0.25 * (20 - (-10)) = 4.4 := by norm_num

theorem ventilation : (1.2:ℝ) * 1005 * 0.5 * 250 / 3600 = 41.875 := by norm_num

/-- Sabine: `log(10⁶) = 6 log 10`, hence `4 · 6 = 24`. -/
theorem sabine_derivation (V c A : ℝ) :
    4 * V * Real.log ((10:ℝ) ^ 6) / (c * A) = 24 * V * Real.log 10 / (c * A) := by
  rw [Real.log_pow]; push_cast; ring

theorem sabine_room : (1.44:ℝ) < 0.161 * 240 / 26.8 ∧ (0.161:ℝ) * 240 / 26.8 < 1.45 := by
  constructor <;> norm_num

theorem mass_law_doubling (m f : ℝ) (hm : 0 < m) (hf : 0 < f) :
    (20 * Real.logb 10 (2 * m * f) - 47) - (20 * Real.logb 10 (m * f) - 47) = 20 * Real.logb 10 2 := by
  rw [mul_assoc, Real.logb_mul (by norm_num) (by positivity)]
  ring

end WikiPhysics.BuildingPhysics
