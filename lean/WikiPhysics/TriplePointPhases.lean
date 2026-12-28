import WikiPhysics.Basic

/-!
# Triple point — נקודה משולשת

* Experimental axiom: the triple point of ammonia, 195.40 K, with a bar of 0.5 K that is OURS (it covers the
  rounding of the four vapour-pressure coefficients). `ammonia_within_error_bar`: the crossing of the two lines is inside.
* `gibbs`: P(C−1)+2 − C(P−1) = C − P + 2. `crossing`: two lines in 1/T cross at one temperature only.
* `latent`, `slopes`, `freeze_dry` (ln 6.117 is a given number, 1.811), `ice_point`: worked numbers.
* `melting_slope`, `depth`: Clapeyron slope −7.4e-8 K/Pa from the specific volumes and latent heat (given values), and −0.73 mK per metre of water.
* `straight_line_failure`: a straight melting line predicts −15.6 °C at 209.9 MPa; the tabulated triple point is at −22 °C. `heat_leak`: 1 kJ melts 3 g.
-/

namespace WikiPhysics.TriplePointPhases

noncomputable section

theorem gibbs (C P : ℤ) : (P * (C - 1) + 2) - C * (P - 1) = C - P + 2 := by ring

theorem crossing (A B a b T : ℝ) (hT : T ≠ 0) (hA : A ≠ B) (h : A - a / T = B - b / T) :
    T = (a - b) / (A - B) := by
  have h1 : A - B ≠ 0 := sub_ne_zero.mpr hA
  rw [eq_div_iff h1]
  have h2 : (A - B) * T = a - b := by
    have h3 : A - B = (a - b) / T := by rw [sub_div]; linarith
    rw [h3, div_mul_cancel₀ _ hT]
  linarith

/-- Measured triple-point temperature of ammonia, K. -/
axiom Tammonia : ℝ
/-- 195.40 K, with our bar of 0.5 K. -/
axiom Tammonia_bar : 194.9 ≤ Tammonia ∧ Tammonia ≤ 195.9

def Tcross : ℝ := (3754 - 3063) / (23.03 - 19.49)

theorem ammonia_within_error_bar : 194.9 ≤ Tcross ∧ Tcross ≤ 195.9 ∧ |Tcross - Tammonia| ≤ 1 := by
  obtain ⟨h1, h2⟩ := Tammonia_bar
  have a : (194.9 : ℝ) ≤ Tcross := by unfold Tcross; norm_num
  have b : Tcross ≤ (195.9 : ℝ) := by unfold Tcross; norm_num
  refine ⟨a, b, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem ammonia_log_pressure : (3.79 : ℝ) < 19.49 - 3063 / Tcross ∧ 19.49 - 3063 / Tcross < (3.81 : ℝ) := by
  unfold Tcross; constructor <;> norm_num

theorem latent : (25400 : ℝ) < R * 3063 ∧ R * 3063 < (25500 : ℝ) ∧ (31200 : ℝ) < R * 3754 ∧ R * 3754 < (31300 : ℝ) := by
  unfold R kB NA; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem slopes : (44.3 : ℝ) < 2.501e6 * 611.657 / (461.52 * 273.16 ^ 2) ∧
    2.501e6 * 611.657 / (461.52 * 273.16 ^ 2) < (44.5 : ℝ) ∧
    (50.2 : ℝ) < 2.834e6 * 611.657 / (461.52 * 273.16 ^ 2) ∧
    2.834e6 * 611.657 / (461.52 * 273.16 ^ 2) < (50.4 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem freeze_dry : (252.7 : ℝ) < 1 / (1 / 273.16 + 461.52 / 2.834e6 * 1.811) ∧
    1 / (1 / 273.16 + 461.52 / 2.834e6 * 1.811) < (252.9 : ℝ) := by constructor <;> norm_num

theorem ice_point : |(0.0075 + 0.0024 : ℝ) - 0.01| < 0.0002 := by rw [abs_lt]; constructor <;> norm_num

theorem gas_thermometer : (373.15 : ℝ) < 273.16 * 1.3661 ∧ 273.16 * 1.3661 < (373.17 : ℝ) := by
  constructor <;> norm_num

def meltSlope : ℝ := 273.16 * (1 / 999.8 - 1 / 916.7) / 333500

theorem melting_slope : (-7.45e-8 : ℝ) < meltSlope ∧ meltSlope < (-7.40e-8 : ℝ) := by
  unfold meltSlope; constructor <;> norm_num

theorem depth : |meltSlope * (999.8 * 9.81) - (-0.73e-3)| < 0.01e-3 ∧ |meltSlope * (999.8 * 9.81) * 0.265 - (-0.19e-3)| < 0.01e-3 := by
  unfold meltSlope; refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem straight_line_failure : |meltSlope * 209.9e6 - (-15.6)| < 0.1 ∧ meltSlope * 209.9e6 > (-22 : ℝ) := by
  unfold meltSlope
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

theorem heat_leak : |(1000 / 333.5 : ℝ) - 3| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.TriplePointPhases
