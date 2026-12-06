import WikiPhysics.Basic

/-!
# Phase (matter) (פאזה (חומר))

* Gibbs phase rule F = C − P + 2: water at the triple point (C = 1, P = 3): F = 0; boiling (P = 2): F = 1;
  a binary eutectic at fixed pressure (F = C − P + 1, P = 3): 0.
* Clausius–Clapeyron for ice → water at 273.15 K (L = 333.55 kJ/kg, ρ_w = 999.84, ρ_ice = 916.7 kg/m³):
  dP/dT ∈ (−1.35, −1.34)·10⁷ Pa/K. Raising the pressure from the triple point (611.657 Pa) to 1 atm lowers the
  melting point by between 7.47 and 7.49 mK.
* Measured: the ice point (air-saturated water, 1 atm) is 0.0100 ± 0.0002 K below the triple point.
  Pressure (7.48 mK) + dissolved air (2.4 mK) is inside; dissolved air alone, or a positive Clapeyron slope,
  is excluded.
* Lever rule, eutectoid steel: (0.76 − 0.022)/(6.70 − 0.022) ∈ (0.110, 0.111) cementite.
* Laplace pressure of a 1 µm water drop: 2·0.0728/10⁻⁶ Pa ∈ (1.43, 1.44) atm.
  Kelvin exponent 2γV_m/(rRT) for r = 1 µm at 20 °C ∈ (0.00107, 0.00108).
-/

namespace WikiPhysics.PhaseMatter

theorem gibbs_rule : (1 : ℤ) - 3 + 2 = 0 ∧ (1 : ℤ) - 2 + 2 = 1 ∧ (2 : ℤ) - 3 + 1 = 0 := by norm_num

theorem clapeyron_ice : (-1.35e7 : ℝ) < 333550 / (273.15 * (1 / 999.84 - 1 / 916.7)) ∧
    333550 / (273.15 * (1 / 999.84 - 1 / 916.7)) < (-1.34e7 : ℝ) := by norm_num

noncomputable def pressureShift : ℝ := (101325 - 611.657) * (273.15 * (1 / 999.84 - 1 / 916.7)) / 333550

theorem pressure_shift_bounds : -0.00749 < pressureShift ∧ pressureShift < -0.00747 := by
  unfold pressureShift; constructor <;> norm_num

axiom icePointDepression : ℝ
axiom icePointDepression_bar : (pm 0.0100 0.0002).mem icePointDepression

theorem pressure_plus_air_within_error_bar (s : ℝ) (h1 : -0.00749 < s) (h2 : s < -0.00747) :
    (pm 0.0100 0.0002).mem (-s + 0.0024) := by
  constructor
  · show (0.0100 : ℝ) - 0.0002 ≤ -s + 0.0024; linarith
  · show -s + 0.0024 ≤ (0.0100 : ℝ) + 0.0002; linarith

theorem air_alone_excluded : ¬ (pm 0.0100 0.0002).mem 0.0024 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem positive_slope_excluded : ¬ (pm 0.0100 0.0002).mem (-0.0075 + 0.0024) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem lever_eutectoid : (0.110 : ℝ) < (0.76 - 0.022) / (6.70 - 0.022) ∧ (0.76 - 0.022) / (6.70 - 0.022) < (0.111 : ℝ) := by
  norm_num

theorem laplace_droplet : (1.43 : ℝ) < 2 * 0.0728 / 1e-6 / 101325 ∧ 2 * 0.0728 / 1e-6 / 101325 < (1.44 : ℝ) := by
  norm_num

theorem kelvin_exponent : (0.00107 : ℝ) < 2 * 0.0728 * 1.8e-5 / (1e-6 * 8.314 * 293.15) ∧
    2 * 0.0728 * 1.8e-5 / (1e-6 * 8.314 * 293.15) < (0.00108 : ℝ) := by norm_num

end WikiPhysics.PhaseMatter
