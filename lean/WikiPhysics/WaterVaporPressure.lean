import WikiPhysics.Basic

/-!
# Vapour pressure of water (לחץ האדים של מים)

* **Experimental axiom.** The normal boiling point of water (pressure 101.325 kPa) on the
  ITS-90 scale, `Tb = 99.974 °C`. The bar `±0.005 °C` is **our** bar (a comfortable margin
  around the tabulated value), not a published uncertainty.
* **Theory.** The Clausius–Clapeyron equation in its ideal-gas form,
  `dP/dT = L P / (R T²)`, evaluated at 100.00 °C with the latent heat
  `L = 40.657 kJ/mol` and the tabulated saturation pressure `P(100 °C) = 101.418 kPa`
  (IAPWS-95 table value, entered as a numeral). A first-order (linear) shift from 100 °C
  down to the pressure 101.325 kPa predicts the boiling point. `boiling_within_error_bar`
  proves that this prediction lies in the bar; `naive_outside_error_bar` proves that the
  old definition "water boils at exactly 100 °C at 1 atm" lies outside it.
* **Derivation.** `cc_ode` proves (with `HasDerivAt`) that
  `P(T) = P₀ exp(-(L/R)(1/T - 1/T₀))` solves the ideal-gas Clausius–Clapeyron equation.
* **Arithmetic.** The slope at 100 °C lies between 3.55 and 3.57 kPa/K, and the absolute
  humidity of air at 25 °C and 50 % relative humidity lies between 11.4 and 11.6 g/m³.
* **Not checked.** The exponential formulas of Magnus, Buck and Antoine are not evaluated
  here (only the linearised Clausius–Clapeyron step is), and the IAPWS table values are
  inputs, not derived.
-/

namespace WikiPhysics.WaterVaporPressure
open WikiPhysics

/-- Molar gas constant, J/(mol K). -/
noncomputable def Rgas : ℝ := 8.314462618
/-- Latent heat of vaporization of water at 100 °C, J/mol. -/
noncomputable def Lvap : ℝ := 40657
/-- Saturation pressure at 100.00 °C (IAPWS-95 table value), Pa. -/
noncomputable def P100 : ℝ := 101418
/-- Standard atmosphere, Pa (exact by definition). -/
noncomputable def Patm : ℝ := 101325
/-- 100 °C in kelvin. -/
noncomputable def T100 : ℝ := 373.15

/-- Ideal-gas Clausius–Clapeyron slope at 100 °C, Pa/K. -/
noncomputable def slope : ℝ := Lvap * P100 / (Rgas * T100 ^ 2)

/-- Predicted normal boiling point in °C: linear shift from 100 °C. -/
noncomputable def Tb_pred : ℝ := 100 - (P100 - Patm) / slope

/-- Measured normal boiling point of water on ITS-90, °C. -/
axiom Tb_meas : ℝ
/-- Our bar: ±0.005 °C around 99.974 °C. -/
axiom Tb_meas_bar : (pm 99.974 0.005).mem Tb_meas

theorem slope_bounds : (3550 : ℝ) < slope ∧ slope < 3570 := by
  unfold slope Lvap P100 Rgas T100
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- The same prediction with the division by the slope written out. -/
theorem Tb_pred_eq :
    Tb_pred = 100 - (P100 - Patm) * (Rgas * T100 ^ 2) / (Lvap * P100) := by
  unfold Tb_pred slope Lvap P100 Rgas T100 Patm
  norm_num

theorem Tb_pred_bounds : (99.9735 : ℝ) < Tb_pred ∧ Tb_pred < 99.9741 := by
  rw [Tb_pred_eq]
  unfold Lvap P100 Rgas T100 Patm
  constructor <;> norm_num

theorem boiling_within_error_bar :
    |Tb_pred - Tb_meas| ≤ 0.0057 := by
  obtain ⟨h1, h2⟩ := Tb_meas_bar
  obtain ⟨p1, p2⟩ := Tb_pred_bounds
  simp only [pm] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- "Water boils at exactly 100 °C at one atmosphere" is excluded by the bar. -/
theorem naive_outside_error_bar : Tb_meas < 100 := by
  obtain ⟨_, h2⟩ := Tb_meas_bar
  simp only [pm] at h2
  linarith

/-- The integrated ideal-gas Clausius–Clapeyron law solves `dP/dT = L P / (R T²)`. -/
theorem cc_ode (P0 L R T0 T : ℝ) (hT : T ≠ 0) (hR : R ≠ 0) :
    HasDerivAt (fun x => P0 * Real.exp (-(L / R) * (x⁻¹ - T0⁻¹)))
      (L * (P0 * Real.exp (-(L / R) * (T⁻¹ - T0⁻¹))) / (R * T ^ 2)) T := by
  have h1 : HasDerivAt (fun x => x⁻¹ - T0⁻¹) (-(T ^ 2)⁻¹) T := (hasDerivAt_inv hT).sub_const _
  have h2 := ((h1.const_mul (-(L / R))).exp).const_mul P0
  convert h2 using 1
  field_simp

/-- Absolute humidity at 25 °C and 50 % RH: ρ_v = φ P_s M / (R T), in kg/m³. -/
theorem humidity_example :
    (0.0114 : ℝ) < 0.5 * 3169.9 * 0.018015 / (8.314462618 * 298.15) ∧
    (0.5 : ℝ) * 3169.9 * 0.018015 / (8.314462618 * 298.15) < 0.0116 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.WaterVaporPressure
