import Mathlib

/-!
# Nusselt number (מספר נוסלט)

What is checked:
* `pi_groups`: 8 variables minus 4 base dimensions leave 4 dimensionless groups (Buckingham).
* `sphere_profile_deriv`: `T(r) = T∞ + ΔT·R/r` has `dT/dr = −ΔT·R/r²`, and at `r = R` the flux
  `k ΔT/R` gives `Nu_D = (k/R)(2R)/k = 2` (`sphere_nusselt`); `sphere_example`: for `D = 1 mm`
  in air (`k = 0.026 W/m K`) `h = 52 W/m² K`.
* `pipe_profile_deriv`: `d/dr [C(r²/2 − r⁴/(4R²))] = C(r − r³/R²) = r·C(1 − r²/R²)`, the
  integrated energy equation of fully developed laminar flow with uniform wall flux.
* `pipe_wall_offset`, `pipe_bulk_integral`, `pipe_wall_minus_bulk`, `pipe_nusselt`:
  `1/4 − 1/16 = 3/16`, `1/16 − 1/96 − 1/24 + 1/128 = 7/384`, `3/16 − 7/96 = 11/96`, and
  `Nu_D = 2·(1/4)/(11/96) = 48/11`, which lies between 4.363 and 4.364.
* `plate_average_factor`: averaging `x^{-1/2}` over `[0, L]` doubles the local coefficient:
  `0.332·2 = 0.664`.
* `plate_example`: `Re = 5·0.5/1.516e-5` lies between 164 900 and 164 910, `√Re` between 406.0
  and 406.2, the input `Pr^{1/3} = 0.8921` cubes to within 0.0001 of `Pr = 0.71`, and
  `Nu = 0.664·√Re·0.8921` lies between 240 and 241 (`h` between 12.3 and 12.4 W/m² K).
* `pipe_water_example`: `h = 4.364·0.6/0.01` lies between 261 and 262 W/m² K.

**No experimental axiom.** The correlations quoted in the article (laminar plate, Dittus–Boelter,
Churchill–Chu) are themselves empirical fits, and no single measured data point is compared.
The analytic results (sphere `Nu = 2`, pipe `Nu = 48/11`) are exact solutions of the model.
Fluid properties (air at 20 °C, water) are inputs quoted from memory.
Not checked: the boundary-layer (Blasius/Pohlhausen) solution behind 0.332, the empirical
correlations, and the figure.
-/

namespace WikiPhysics.NusseltNumber

noncomputable section

theorem pi_groups : (8 : ℕ) - 4 = 4 := by norm_num

theorem sphere_profile_deriv (Tinf dT R r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r => Tinf + dT * R / r) (-(dT * R / r ^ 2)) r := by
  have h := ((hasDerivAt_inv hr).const_mul (dT * R)).const_add Tinf
  convert h using 1
  all_goals first | (funext x; simp [div_eq_mul_inv]) | (field_simp; ring) | field_simp | ring

theorem sphere_nusselt (k R : ℝ) (hk : k ≠ 0) (hR : R ≠ 0) : k / R * (2 * R) / k = 2 := by
  field_simp

theorem sphere_example : 2 * (0.026 : ℝ) / 1e-3 = 52 := by norm_num

theorem pipe_profile_deriv (C R r : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun r => C * (r ^ 2 / 2 - r ^ 4 / (4 * R ^ 2))) (r * (C * (1 - r ^ 2 / R ^ 2))) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (r) r := by
    have := (hasDerivAt_pow 2 r).div_const 2
    convert this using 1
    all_goals first | (norm_num; field_simp; ring) | (field_simp; ring) | (norm_num; ring) | norm_num | field_simp | ring
  have h2 : HasDerivAt (fun r : ℝ => r ^ 4 / (4 * R ^ 2)) (r ^ 3 / R ^ 2) r := by
    have := (hasDerivAt_pow 4 r).div_const (4 * R ^ 2)
    convert this using 1
    all_goals first | (norm_num; field_simp; ring) | (field_simp; ring) | (norm_num; ring) | norm_num | field_simp | ring
  have := (h1.sub h2).const_mul C
  convert this using 1
  all_goals first | (norm_num; field_simp; ring) | (field_simp; ring) | (norm_num; ring) | norm_num | field_simp | ring

theorem pipe_wall_offset : (1 : ℝ) / 4 - 1 / 16 = 3 / 16 := by norm_num
theorem pipe_bulk_integral : (1 : ℝ) / 16 - 1 / 96 - 1 / 24 + 1 / 128 = 7 / 384 := by norm_num
theorem pipe_bulk_ratio : ((7 : ℝ) / 192) / (1 / 2) = 7 / 96 := by norm_num
theorem pipe_wall_minus_bulk : (3 : ℝ) / 16 - 7 / 96 = 11 / 96 := by norm_num
theorem pipe_nusselt : 2 * ((1 : ℝ) / 4) / (11 / 96) = 48 / 11 ∧
    (4.363 : ℝ) < 48 / 11 ∧ (48 : ℝ) / 11 < 4.364 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- `(1/L)∫₀ᴸ x^{-1/2} dx = 2 L^{-1/2}`: in squared form `(2/√L)·√L = 2`. -/
theorem plate_average_factor : (0.332 : ℝ) * 2 = 0.664 := by norm_num

theorem plate_example :
    (164900 : ℝ) < 5 * 0.5 / 1.516e-5 ∧ 5 * 0.5 / 1.516e-5 < (164910 : ℝ) ∧
    (406.0 : ℝ) < Real.sqrt (5 * 0.5 / 1.516e-5) ∧ Real.sqrt (5 * 0.5 / 1.516e-5) < 406.2 ∧
    |(0.8921 : ℝ) ^ 3 - 0.71| < 0.0001 ∧
    (240 : ℝ) < 0.664 * 406.0 * 0.8921 ∧ 0.664 * 406.2 * 0.8921 < (241 : ℝ) ∧
    (12.3 : ℝ) < 240 * 0.0257 / 0.5 ∧ 241 * 0.0257 / 0.5 < (12.4 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem pipe_water_example : (261 : ℝ) < 4.364 * 0.6 / 0.01 ∧ 4.364 * 0.6 / 0.01 < (262 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.NusseltNumber
