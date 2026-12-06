import WikiPhysics.Basic

/-!
# Superheated steam — worked numbers (properties from IAPWS-IF97 / IAPWS-95)

* Rankine cycle 100 bar → 0.1 bar, pump work 10.09 kJ/kg:
  saturated steam (h = 2725.47, s = 5.61589): exit quality 0.662, efficiency 37.2 %;
  superheated to 500 °C (h = 3375.06, s = 6.59932): exit quality 0.793, efficiency 40.2 %;
* superheated steam at 1 atm, 200 °C: Z = pv/RT ≈ 0.995;
* the Clapeyron equation at 25 °C: L = T(v_g − v_f) dp/dT = 2441.7 kJ/kg = 43 987 J/mol;
  adding the vapour non-ideality (h_ideal − h_sat = 26.6 J/mol) gives the standard enthalpy of
  vaporization 44 014 J/mol. NBS calorimetry (Rossini 1939): 44 007 ± 13 int. J/mol
  = 44 014.3 ± 13 J/mol. The real-gas value is inside the bar; the ideal-gas Clausius–Clapeyron
  value R T² d(ln p)/dT = 44 061 J/mol is excluded.
-/

namespace WikiPhysics.SuperheatedSteam

/-- Condenser at 10 kPa. -/
def hf : ℝ := 191.81
def hfg : ℝ := 2392.07
def sf : ℝ := 0.64922
def sfg : ℝ := 7.49968
def wp : ℝ := 10.09

theorem pump_work : (10.08 : ℝ) < 0.00101026 * (10000 - 10) ∧ (0.00101026 : ℝ) * (10000 - 10) < 10.10 := by
  constructor <;> norm_num

/-- Saturated-steam cycle. -/
theorem quality_saturated : (0.662 : ℝ) < (5.61589 - sf) / sfg ∧ (5.61589 - sf) / sfg < 0.663 := by
  unfold sf sfg; constructor <;> norm_num

theorem efficiency_saturated (x : ℝ) (h1 : 0.66226 < x) (h2 : x < 0.66227) :
    (0.372 : ℝ) < ((2725.47 - (hf + x * hfg)) - wp) / (2725.47 - (hf + wp)) ∧
    ((2725.47 - (hf + x * hfg)) - wp) / (2725.47 - (hf + wp)) < 0.3725 := by
  unfold hf hfg wp
  have hd : (0:ℝ) < 2725.47 - (191.81 + 10.09) := by norm_num
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- Superheated-steam cycle (500 °C). -/
theorem quality_superheated : (0.793 : ℝ) < (6.59932 - sf) / sfg ∧ (6.59932 - sf) / sfg < 0.794 := by
  unfold sf sfg; constructor <;> norm_num

theorem efficiency_superheated (x : ℝ) (h1 : 0.79338 < x) (h2 : x < 0.79339) :
    (0.4015 : ℝ) < ((3375.06 - (hf + x * hfg)) - wp) / (3375.06 - (hf + wp)) ∧
    ((3375.06 - (hf + x * hfg)) - wp) / (3375.06 - (hf + wp)) < 0.402 := by
  unfold hf hfg wp
  have hd : (0:ℝ) < 3375.06 - (191.81 + 10.09) := by norm_num
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- Carnot limit between 500 °C and 45.81 °C. -/
theorem carnot : (0.588 : ℝ) < 1 - 318.96 / 773.15 ∧ (1 : ℝ) - 318.96 / 773.15 < 0.589 := by
  constructor <;> norm_num

/-- Z at 0.101325 MPa, 200 °C, v = 2.17249 m³/kg, R = 461.526 J/kg·K. -/
theorem compressibility : (0.994 : ℝ) < 0.101325e6 * 2.17249 / (461.526 * 473.15) ∧
    (0.101325e6 : ℝ) * 2.17249 / (461.526 * 473.15) < 0.995 := by
  constructor <;> norm_num

/-- Clapeyron at 25 °C: 298.15 × (43.3402 − 0.0010030) × 188.974 ∈ (2.4415, 2.4419) × 10⁶ J/kg. -/
theorem clapeyron_25C : (2.4415e6 : ℝ) < 298.15 * (43.3402 - 0.0010030) * 188.974 ∧
    (298.15 : ℝ) * (43.3402 - 0.0010030) * 188.974 < 2.4419e6 := by
  constructor <;> norm_num

/-- NBS: 44 007 ± 13 int. J/mol, 1 int. J = 1.000165 J. -/
theorem nbs_conversion : (44014.2 : ℝ) < 44007 * 1.000165 ∧ (44007 : ℝ) * 1.000165 < 44014.3 := by
  constructor <;> norm_num

axiom Lvap_exp : ℝ
axiom Lvap_measured : (pm 44014.3 13).mem Lvap_exp

/-- Saturated L (43 987.45) + non-ideality (26.59) — real-gas thermodynamics. -/
theorem real_gas_within_error_bar : (pm 44014.3 13).mem (43987.45 + 26.59) := by
  constructor <;> norm_num

/-- Ideal-gas Clausius–Clapeyron: R T² (dp/dT)/p = 8.314462618 × 298.15² × 188.974 / 3169.93. -/
theorem ideal_CC_value : (44060 : ℝ) < 8.314462618 * 298.15 ^ 2 * 188.974 / 3169.93 ∧
    (8.314462618 : ℝ) * 298.15 ^ 2 * 188.974 / 3169.93 < 44062 := by
  constructor <;> norm_num

theorem ideal_CC_excluded : ¬ (pm 44014.3 13).mem (8.314462618 * 298.15 ^ 2 * 188.974 / 3169.93) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.SuperheatedSteam
