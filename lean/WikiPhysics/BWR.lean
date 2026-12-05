import WikiPhysics.Basic
import WikiPhysics.BermanFlow

/-!
# כור מים רותחים — numbers of a boiling water reactor

* steam quality at the core exit from the core and steam flows, and the homogeneous void fraction;
* thermal power from the steam flow and the enthalpy rise; Carnot limit;
* the fuel-pin temperature rise `q'/(4πk)` from the heat equation;
* core-damage-frequency arithmetic for the ESBWR claim;
* nitrogen-16 decay in the turbine hall.
-/

namespace WikiPhysics.BWR
open WikiPhysics

/-- 75 atm in MPa. -/
theorem pressure : 7.59 < (75 : ℝ) * 0.101325 ∧ (75 : ℝ) * 0.101325 < 7.6 := by
  constructor <;> norm_num

/-- Core exit steam quality: 6.5 × 10⁶ kg/h of steam in 45 × 10⁶ kg/h of core flow. -/
theorem quality : 0.144 < (6.5e6 : ℝ) / 45e6 ∧ (6.5e6 : ℝ) / 45e6 < 0.145 := by
  constructor <;> norm_num

/-- Saturated water at 7 MPa: liquid 739.7 kg/m³, vapour 36.5 kg/m³. With equal phase velocities
(homogeneous flow) the void fraction is `α = 1/(1 + ((1−x)/x)(ρ_g/ρ_l))`: at x = 0.144, α ≈ 77%. -/
theorem void_homogeneous :
    (0.77 : ℝ) < 1 / (1 + (1 - 0.144) / 0.144 * (36.5 / 739.7)) ∧
    1 / (1 + (1 - 0.144) / 0.144 * (36.5 / 739.7)) < (0.78 : ℝ) := by
  constructor <;> norm_num

/-- Thermal power: 6.5 × 10⁶ kg/h = 1805.6 kg/s of steam, each kilogram heated from feedwater
(≈ 920 kJ/kg at 215 °C) to saturated steam (2772.6 kJ/kg): about 3.35 GW. -/
theorem thermal_power :
    3.3e9 < (6.5e6 / 3600 : ℝ) * ((2772.6 - 920) * 1000) ∧
    (6.5e6 / 3600 : ℝ) * ((2772.6 - 920) * 1000) < 3.4e9 := by
  constructor <;> norm_num

/-- Carnot limit between 559 K (286 °C) and 300 K: about 46%. -/
theorem carnot : 0.46 < 1 - (300 : ℝ) / 559 ∧ 1 - (300 : ℝ) / 559 < 0.47 := by
  constructor <;> norm_num

/-! ### Fuel-pin temperature -/

/-- `T(r) = T_c − a r²` has `dT/dr = −2 a r`. -/
theorem pin_dT (Tc a r0 : ℝ) : HasDerivAt (fun r : ℝ => Tc - a * r ^ 2) (-2 * a * r0) r0 :=
  ((BermanFlow.d_mono a 1 r0).const_sub Tc).congr_deriv (by push_cast; ring)

/-- and `d/dr (r · dT/dr) = −4 a r`, so `(1/r) d/dr (r dT/dr) = −4a`: the heat equation
`(k/r)(r T')' = −q'''` holds with `a = q'''/(4k)`. -/
theorem pin_flux (a r0 : ℝ) : HasDerivAt (fun r : ℝ => r * (-2 * a * r)) (-4 * a * r0) r0 :=
  ((hasDerivAt_id' r0).mul ((hasDerivAt_id' r0).const_mul (-2 * a))).congr_deriv (by ring)

/-- With `q''' = q'/(πR²)`, the centre-to-surface rise `a R² = q'''R²/(4k)` is `q'/(4πk)`,
independent of the pellet radius. -/
theorem pin_rise (q k R : ℝ) (hk : k ≠ 0) (hR : R ≠ 0) :
    q / (Real.pi * R ^ 2) / (4 * k) * R ^ 2 = q / (4 * Real.pi * k) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

/-- At the limit 43 kW/m with `k = 3 W/(m·K)`: about 1140 K. -/
theorem pin_rise_value : 1140 < 43000 / (4 * Real.pi * 3) ∧ 43000 / (4 * Real.pi * 3) < 1141 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < 4 * Real.pi * 3 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- 13 kW/ft in kW/m. -/
theorem lhgr_units : 42.6 < (13 : ℝ) / 0.3048 ∧ (13 : ℝ) / 0.3048 < 42.7 := by
  constructor <;> norm_num

/-! ### Core damage frequency -/

/-- At 3 × 10⁻⁸ per reactor-year over a 100-year life, one expected event needs about 333 000
reactors (not 3 million); 3 million reactors would expect 9 events. -/
theorem esbwr_fleet : (1 : ℝ) / (3e-8 * 100) = 1e6 / 3 ∧ (3e6 : ℝ) * 3e-8 * 100 = 9 := by
  constructor <;> norm_num

/-! ### Nitrogen-16 -/

/-- Eight half-lives of N-16 (7.13 s) take 57 s and leave 1/256 < 0.4% of the activity. -/
theorem n16 : (8 : ℝ) * 7.13 = 57.04 ∧ (1 / 2 : ℝ) ^ 8 = 1 / 256 ∧ (1 / 256 : ℝ) < 0.004 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end WikiPhysics.BWR
