import WikiPhysics.Basic

/-!
# Thermodynamic work — עבודה (תרמודינמיקה)

* `isothermal_integral`: ∫_{V}^{2V} (A/x) dx = A·log 2 for V > 0.
* `isobaric`, `isothermal`: with the exact R of WikiPhysics.Basic and T = 300 K, RT is between 2494.3 and
  2494.4 J and RT·log 2 between 1728.9 and 1729.0 J.
* `step`: one step against the final pressure gives RT(1 − 1/r); `steps_below_reversible`: for every r > 1
  this is less than the reversible RT·log r, so stepped expansion always yields less work.
* `cycle`: the rectangular cycle does 100 J. `signs`: the two sign conventions agree.
* `collision`: ½m[v² − (v−2u)²] = 2mu(v − u).
* `boiling`: 101325·1.671/2.257e6 is between 7.5% and 7.51%. `fuel_cell`: 237100/(2·96485) is between
  1.228 and 1.229 V.
Not checked: the adiabatic value (2^{2/3}), computed numerically, and the Jarzynski equality.
No experimental axiom: latent heat, volumes and ΔG are entered as plain tabulated numbers.
-/

namespace WikiPhysics.ThermodynamicWork

noncomputable section

theorem isothermal_integral (A V : ℝ) (hV : 0 < V) :
    ∫ x in V..(2 * V), A / x = A * Real.log 2 := by
  have h0 : (0 : ℝ) ∉ Set.uIcc V (2 * V) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h; linarith [h.1]
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv h0, mul_div_assoc, div_self hV.ne', mul_one]

theorem isobaric : 2494.3 < R * 300 ∧ R * 300 < 2494.4 := by
  unfold R kB NA; constructor <;> norm_num

theorem isothermal : 1728.9 < R * 300 * Real.log 2 ∧ R * 300 * Real.log 2 < 1729.0 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have c1 : (2494.33 : ℝ) < R * 300 := by unfold R kB NA; norm_num
  have c2 : R * 300 < (2494.34 : ℝ) := by unfold R kB NA; norm_num
  constructor <;> nlinarith

theorem step (RT V r : ℝ) (hV : V ≠ 0) (hr : r ≠ 0) :
    RT / (r * V) * (r * V - V) = RT * (1 - 1 / r) := by
  have h : RT / (r * V) * (r * V - V) = RT * ((r * V - V) / (r * V)) := by ring
  rw [h, sub_div, div_self (mul_ne_zero hr hV)]
  congr 2
  rw [div_eq_div_iff (mul_ne_zero hr hV) hr]; ring

theorem steps_below_reversible (RT r : ℝ) (hRT : 0 < RT) (hr : 1 < r) :
    RT * (1 - 1 / r) < RT * Real.log r := by
  have h0 : 0 < 1 / r := by positivity
  have h1 : 1 / r ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by linarith)]; linarith
  have h2 := Real.log_lt_sub_one_of_pos h0 h1
  have h3 : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  apply mul_lt_mul_of_pos_left _ hRT
  linarith

theorem one_step : 1247 < R * 300 * (1 - 1 / 2) ∧ R * 300 * (1 - 1 / 2) < 1248 := by
  unfold R kB NA; constructor <;> norm_num

theorem cycle : (200000 : ℝ) * (0.002 - 0.001) + 100000 * (0.001 - 0.002) = 100 := by norm_num

theorem signs (Q W dU : ℝ) : dU = Q - W ↔ dU = Q + (-W) := by
  constructor <;> intro h <;> linarith

theorem collision (m v u : ℝ) : 1 / 2 * m * (v ^ 2 - (v - 2 * u) ^ 2) = 2 * m * u * (v - u) := by ring

theorem boiling : (0.075 : ℝ) < 101325 * 1.671 / 2257000 ∧ 101325 * 1.671 / 2257000 < (0.0751 : ℝ) := by
  constructor <;> norm_num

theorem fuel_cell : (1.228 : ℝ) < 237100 / (2 * 96485) ∧ 237100 / (2 * 96485) < (1.229 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.ThermodynamicWork
