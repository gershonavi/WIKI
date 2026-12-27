import WikiPhysics.Basic

/-!
# Water vapor — אדי מים

* `clausius_clapeyron`: e(T) = A exp(−L/(R_v T)) satisfies e′ = L e/(R_v T²).
* `seven_percent`: L/(R_v T²) at 15 °C is between 0.065 and 0.066 per kelvin.
* `humid_air_lighter`: at fixed pressure and temperature, replacing dry air by vapor lowers the density when R_v > R_d; `humid_numbers`.
* `winter_room`, `sweat`, `water_cycle`, `steam_volume`, `feedback`: worked numbers.

**Experimental axiom**: saturation pressure of water at 90 °C, 70.2 ± 0.5 kPa (steam-table value; the bar is OURS and covers the
approximations of constant latent heat and ideal vapor). `boiling_within_error_bar`: the Clausius–Clapeyron formula started from
101.325 kPa at 100 °C falls in the bar.

**Not checked:** the empirical formula used for the table and figure, climate feedback parameters (rounded inputs).
-/

namespace WikiPhysics.WaterVapor

noncomputable section

theorem clausius_clapeyron (A L Rv T : ℝ) (hR : Rv ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun t => A * Real.exp (-(L / (Rv * t)))) (L / (Rv * T ^ 2) * (A * Real.exp (-(L / (Rv * T))))) T := by
  have h1 : HasDerivAt (fun t : ℝ => -(L / Rv * t⁻¹)) (L / Rv * (T ^ 2)⁻¹) T := by
    have h := ((hasDerivAt_inv hT).const_mul (L / Rv)).neg
    convert h using 1
    ring
  have h2 := (h1.exp).const_mul A
  have e1 : (fun t => A * Real.exp (-(L / (Rv * t)))) = fun t => A * Real.exp (-(L / Rv * t⁻¹)) := by
    funext t; rw [div_mul_eq_div_div, div_eq_mul_inv (L / Rv) t]
  rw [e1]
  convert h2 using 1
  rw [div_mul_eq_div_div L Rv T, div_eq_mul_inv (L / Rv) T, div_mul_eq_div_div L Rv (T ^ 2), div_eq_mul_inv (L / Rv) (T ^ 2)]
  ring

theorem seven_percent : (0.065 : ℝ) < 2.5e6 / (461.5 * 288.15 ^ 2) ∧ 2.5e6 / (461.5 * 288.15 ^ 2) < (0.066 : ℝ) := by
  constructor <;> norm_num

theorem humid_air_lighter (p e Rd Rv T : ℝ) (he : 0 < e) (hd : 0 < Rd) (hR : Rd < Rv) (hT : 0 < T) :
    (p - e) / (Rd * T) + e / (Rv * T) < p / (Rd * T) := by
  have h : e / (Rv * T) < e / (Rd * T) := by
    apply div_lt_div_of_pos_left he (by positivity)
    exact mul_lt_mul_of_pos_right hR hT
  rw [sub_div]; linarith

theorem humid_numbers : |(101325 - 4246) / (287.05 * 303.15) + 4246 / (461.5 * 303.15) - (1.146 : ℝ)| < 0.001 ∧
    |101325 / (287.05 * 303.15) - (1.1644 : ℝ)| < 0.0001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem winter_room : |6.11 / 26.43 - (0.231 : ℝ)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem sweat : |2.43e6 / (70 * 3470) - (10 : ℝ)| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem water_cycle : |1.29e16 / 5.1e14 - (25.3 : ℝ)| < 0.01 ∧ |25.3 / (1000 / 365.25) - (9.2 : ℝ)| < 0.1 ∧
    |1000 * 2.5e6 / 3.156e7 - (79.2 : ℝ)| < 0.1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem steam_volume : |461.5 * 373.15 / 101325 - (1.70 : ℝ)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem feedback : |3.9 / 3.2 - (1.2 : ℝ)| < 0.05 ∧ |3.9 / (3.2 - 1.3) - (2.1 : ℝ)| < 0.05 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

axiom es90 : ℝ
/-- kPa, saturation pressure at 90 °C (steam tables; our bar) -/
axiom es90_bar : (pm 70.2 0.5).mem es90

/-- Clausius–Clapeyron from 100 °C to 90 °C with L = 2.27e6 J/kg -/
def pred90 : ℝ := 101.325 * Real.exp (-(2.27e6 / 461.5 * (1 / 363.15 - 1 / 373.15)))

theorem boiling_within_error_bar : (pm 70.2 0.5).mem pred90 := by
  set x : ℝ := 2.27e6 / 461.5 * (1 / 363.15 - 1 / 373.15) with hx
  have x1 : (0.3629 : ℝ) < x := by rw [hx]; norm_num
  have x2 : x < (0.3631 : ℝ) := by rw [hx]; norm_num
  have hp : pred90 = 101.325 * Real.exp (-x) := rfl
  -- upper bound: exp(-x) < exp(-0.3629) = 1 / exp(0.3629)
  have q1 : (1.4373 : ℝ) < Real.exp 0.3629 := by
    have h := Real.sum_le_exp_of_nonneg (x := 0.3629) (by norm_num) 5
    refine lt_of_lt_of_le ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have q2 : Real.exp 0.3631 < (1.4380 : ℝ) := by
    have h := Real.exp_bound' (x := 0.3631) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine lt_of_le_of_lt h ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have e1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have r1 : (1.4373 : ℝ) < Real.exp x := lt_trans q1 (Real.exp_lt_exp.mpr x1)
  have r2 : Real.exp x < 1.4380 := lt_trans (Real.exp_lt_exp.mpr x2) q2
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  have b1 : Real.exp (-x) < 0.6960 := by
    by_contra hc
    push_neg at hc
    have h := mul_le_mul hc r1.le (by norm_num) hpos.le
    rw [e1] at h
    norm_num at h
  have b2 : (0.6950 : ℝ) < Real.exp (-x) := by
    by_contra hc
    push_neg at hc
    have h := mul_le_mul hc r2.le (Real.exp_pos x).le (by norm_num)
    rw [e1] at h
    norm_num at h
  constructor
  · show (70.2 - 0.5 : ℝ) ≤ pred90
    rw [hp]; linarith
  · show pred90 ≤ (70.2 + 0.5 : ℝ)
    rw [hp]; linarith

end

end WikiPhysics.WaterVapor
