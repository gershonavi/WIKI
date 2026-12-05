import WikiPhysics.Basic

/-!
# Environmental impact of wind power

Checks for the Hebrew article "השפעה סביבתית של אנרגיית רוח":

* land use: on a grid with spacing `a D × b D`, the power per unit land area does not depend on the
  rotor diameter `D`; with `7D × 5D`, 200 W per m² of rotor gives ≈ 4.5 W/m² of land;
* surface power densities (van Zalk & Behrens 2018): thermal plants need 73–262 times less land
  than wind (1.84 W/m²) — about two orders of magnitude, not three;
* greenhouse-gas payback: 11 g/kWh embodied versus 500 g/kWh displaced, over 20 years: 0.44 years;
* noise: moving from 300 m to 1500 m reduces intensity 25-fold, i.e. by 13.8–14 dB
  (25⁵ < 10⁷ and 10⁶⁹ < 25⁵⁰);
* bats: the dynamic pressure at a blade tip moving at 77 m/s is about 3.6 kPa;
* shadow flicker of a 3-bladed rotor at 15 rpm: 0.75 Hz, far below the 3 Hz photosensitivity range;
* birds per GWh: fossil fuels 5.18 vs wind 0.269 — about 19 times more;
* Jensen wake model: with `C_T = 0.8`, the initial deficit is `1 - √0.2 ≈ 0.553`; at 7 D onshore
  (`k = 0.075`) the deficit is ≈ 13 % and a turbine in the wake produces ≈ 65 % of the power.
-/

namespace WikiPhysics.WindImpact

open WikiPhysics

/-! ## Land use -/

/-- Rotor area `πD²/4` times power per rotor area `p`, over a land cell `aD × bD`. -/
theorem spacing_independent (D a b p : ℝ) (hD : D ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Real.pi * D ^ 2 / 4 * p) / (a * D * (b * D)) = Real.pi * p / (4 * a * b) := by
  field_simp <;> ring

theorem spacing_example : 4.4 < Real.pi * 200 / (4 * 7 * 5) ∧ Real.pi * 200 / (4 * 7 * 5) < 4.5 := by
  have := Real.pi_gt_d2
  have := Real.pi_lt_d4
  constructor <;> nlinarith

theorem density_ratios : (73 : ℝ) < 135.1 / 1.84 ∧ (130 : ℝ) < 240.8 / 1.84 ∧
    (482.1 : ℝ) / 1.84 < 263 ∧ (3.6 : ℝ) < 6.63 / 1.84 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- None of the thermal plants is 1000 times denser than wind. -/
theorem not_three_orders : (482.1 : ℝ) / 1.84 < 1000 := by norm_num

/-! ## Greenhouse-gas payback -/

theorem ghg_payback : (20 : ℝ) * (11 / 500) = 0.44 := by norm_num

/-! ## Noise -/

/-- Inverse-square law: intensity falls as `(300/1500)² = 1/25`. -/
theorem inverse_square : ((300 : ℝ) / 1500) ^ 2 = 1 / 25 := by norm_num

/-- `10 log₁₀ 25` lies between 13.8 and 14: `10⁶⁹ < 25⁵⁰` and `25⁵ < 10⁷`. -/
theorem db_bounds : (10 : ℕ) ^ 69 < 25 ^ 50 ∧ (25 : ℕ) ^ 5 < 10 ^ 7 := by norm_num

/-! ## Bats -/

theorem tip_pressure : (3600 : ℝ) < 0.5 * 1.225 * 77 ^ 2 ∧ (0.5 : ℝ) * 1.225 * 77 ^ 2 < 3650 := by
  constructor <;> norm_num

/-! ## Shadow flicker -/

theorem flicker : (3 : ℝ) * 15 / 60 = 0.75 ∧ (0.75 : ℝ) < 3 := by constructor <;> norm_num

/-! ## Birds -/

theorem birds_ratio : (19 : ℝ) < 5.18 / 0.269 ∧ (5.18 : ℝ) / 0.269 < 19.3 := by
  constructor <;> norm_num

/-! ## Wake -/

theorem wake_initial : 0.552 < 1 - Real.sqrt 0.2 ∧ 1 - Real.sqrt 0.2 < 0.553 := by
  have s1 : (0.447 : ℝ) < Real.sqrt 0.2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 0.2 < (0.448 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- At 7 D with `k = 0.075` the wake has widened by `(1 + 2·0.075·7)² = 4.2025`. -/
theorem wake_seven : (1 + 2 * 0.075 * 7 : ℝ) ^ 2 = 4.2025 := by norm_num

theorem wake_power : (0.13 : ℝ) < 0.553 / 4.2025 ∧ (0.552 : ℝ) / 4.2025 < 0.1315 ∧
    (0.65 : ℝ) < (1 - 0.1315) ^ 3 ∧ (1 - 0.13 : ℝ) ^ 3 < 0.66 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Waste -/

theorem waste_ratios : (258 : ℝ) < 750 / 2.9 ∧ (26 : ℝ) < 78 / 2.9 := by
  constructor <;> norm_num

end WikiPhysics.WindImpact
