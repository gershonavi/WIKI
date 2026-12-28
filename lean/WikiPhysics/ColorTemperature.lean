import WikiPhysics.Basic

/-!
# Color temperature (טמפרטורת צבע)

**Experimental axiom:** the solar irradiance at 1 au, `1361 ± 1 W/m²` (a standard value; the
bar is **ours**, somewhat wider than published uncertainties).
* `solar_effective_within_error_bar`: a black body of 5772 K with the solar radius gives an irradiance in the bar;
* `solar_colour_outside_error_bar`: the colour temperature 5900 K, used as if it were an effective
  temperature, gives about 1486 W/m², far outside. The two temperatures are different quantities.

Exact checks:
* `mired_filter`: 3200 K to 5500 K is a shift between 130.6 and 130.7 mired; `mired_additive`: a filter with
  transmission `exp(−c₂ d/λ)` turns `exp(−c₂/(λT))` into the same law with `1/T + d`;
* `mccamy_d65`, `mccamy_a`: McCamy's cubic gives 6500–6510 K for `(0.3127, 0.3290)` and 2852–2860 K for
  `(0.44757, 0.40745)`, whose defined values are 6504 and 2856 K;
* `d65_shift`: `6500·1.4388/1.438` lies between 6503 and 6504;
* `wien_peaks`: `2.897772e6/T` nm for 2700, 5772 and 6500 K;
* `two_colour`: the two-wavelength constant `c₂(1/450 − 1/650)` lies between 9837 and 9839 K, and dividing it by
  3.5136 gives 2800 K to 0.1 %.

Not checked: colour matching functions, the Planckian locus and the figure.
* The irradiance 1361 was looked up: SORCE/TIM gives 1360.8 ± 0.5 W/m² (Kopp and Lean 2011). `solar_published_bar`: the same black body lies inside the published bar as well.
* `ratio_sensitivity`: dT/T = −(T/C) dQ/Q; `d65_uv`: (u, v) of D65 and its distance from the 6504 K black body (locus point from numerical integration, decimal input). `just_noticeable`: 5.5 mired in kelvin.
-/

namespace WikiPhysics.ColorTemperature

open WikiPhysics

noncomputable section

axiom irradiance : ℝ
axiom irradiance_measured : (pm 1361 1).mem irradiance

/-- `σ T⁴ (R/d)²`, with `R = 6.957e8 m` and `d = 1.495979e11 m` -/
def irr (T : ℝ) : ℝ := 5.670374e-8 * T ^ 4 * (6.957e8 / 1.495979e11) ^ 2

theorem solar_effective_within_error_bar : (pm 1361 1).mem (irr 5772) := by
  constructor
  · show (1361 : ℝ) - 1 ≤ irr 5772; unfold irr; norm_num
  · show irr 5772 ≤ (1361 : ℝ) + 1; unfold irr; norm_num

theorem solar_colour_outside_error_bar : irradiance < irr 5900 := by
  obtain ⟨_, h2⟩ := irradiance_measured
  have h2' : irradiance ≤ (1361 : ℝ) + 1 := h2
  have : (1480 : ℝ) < irr 5900 := by unfold irr; norm_num
  linarith

theorem mired_filter : (130.6 : ℝ) < 1e6 / 3200 - 1e6 / 5500 ∧
    1e6 / 3200 - 1e6 / 5500 < (130.7 : ℝ) := by
  constructor <;> norm_num

theorem mired_additive (c2 lam T d : ℝ) :
    Real.exp (-c2 / lam * (1 / T)) * Real.exp (-c2 / lam * d) = Real.exp (-c2 / lam * (1 / T + d)) := by
  rw [← Real.exp_add]; congr 1; ring

def mcN (x y : ℝ) : ℝ := (x - 0.3320) / (0.1858 - y)
def mccamy (x y : ℝ) : ℝ := 449 * mcN x y ^ 3 + 3525 * mcN x y ^ 2 + 6823.3 * mcN x y + 5520.33

theorem mccamy_d65 : (6500 : ℝ) < mccamy 0.3127 0.3290 ∧ mccamy 0.3127 0.3290 < (6510 : ℝ) := by
  unfold mccamy mcN; constructor <;> norm_num

theorem mccamy_a : (2852 : ℝ) < mccamy 0.44757 0.40745 ∧ mccamy 0.44757 0.40745 < (2860 : ℝ) := by
  unfold mccamy mcN; constructor <;> norm_num

theorem d65_shift : (6503 : ℝ) < 6500 * 1.4388 / 1.438 ∧ 6500 * 1.4388 / 1.438 < (6504 : ℝ) := by
  constructor <;> norm_num

theorem wien_peaks : (1073 : ℝ) < 2.897772e6 / 2700 ∧ 2.897772e6 / 2700 < (1074 : ℝ) ∧
    (502 : ℝ) < 2.897772e6 / 5772 ∧ 2.897772e6 / 5772 < (503 : ℝ) ∧
    (445 : ℝ) < 2.897772e6 / 6500 ∧ 2.897772e6 / 6500 < (446 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem two_colour : (9837 : ℝ) < 1.438777e7 * (1 / 450 - 1 / 650) ∧
    1.438777e7 * (1 / 450 - 1 / 650) < (9839 : ℝ) ∧
    (2797 : ℝ) < 1.438777e7 * (1 / 450 - 1 / 650) / 3.5136 ∧
    1.438777e7 * (1 / 450 - 1 / 650) / 3.5136 < (2803 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

axiom irrTIM : ℝ
axiom irrTIM_measured : (pm 1360.8 0.5).mem irrTIM

theorem solar_published_bar : (pm 1360.8 0.5).mem (irr 5772) := by
  constructor
  · show (1360.8 : ℝ) - 0.5 ≤ irr 5772
    unfold irr; norm_num
  · show irr 5772 ≤ (1360.8 : ℝ) + 0.5
    unfold irr; norm_num

theorem ratio_sensitivity (C T : ℝ) (hT : T ≠ 0) : HasDerivAt (fun s => C * s⁻¹) (-(C / T ^ 2)) T := by
  have h := (hasDerivAt_inv hT).const_mul C
  convert h using 1
  rw [mul_neg, div_eq_mul_inv]

theorem sensitivity_values : |(2800 ^ 2 / 9838 * 0.01 : ℝ) - 8| < 0.1 ∧ |(6500 ^ 2 / 9838 * 0.01 : ℝ) - 43| < 0.1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem d65_uv : |(4 * 0.3127 / (-2 * 0.3127 + 12 * 0.3290 + 3) : ℝ) - 0.1978| < 0.0001 ∧ |(6 * 0.3290 / (-2 * 0.3127 + 12 * 0.3290 + 3) : ℝ) - 0.3122| < 0.0001 ∧
    (0.0031 : ℝ) ^ 2 < (0.2004 - 0.1978) ^ 2 + (0.3122 - 0.3104) ^ 2 ∧ (0.2004 - 0.1978) ^ 2 + (0.3122 - 0.3104) ^ 2 < (0.0033 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num

theorem just_noticeable : |(5.5 * 2700 ^ 2 / 1e6 : ℝ) - 40| < 0.2 ∧ |(5.5 * 6500 ^ 2 / 1e6 : ℝ) - 232| < 1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.ColorTemperature
