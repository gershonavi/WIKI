import Mathlib

/-!
# Local thermodynamic equilibrium — שיווי משקל תרמודינמי מקומי

* `two_level_solution`: the rate balance N₁·n·q₁₂ = N₂(n·q₂₁ + A) with q₁₂ = b·q₂₁ gives
  N₂/N₁ = b/(1 + n_cr/n), n_cr = A/q₂₁; `two_level_below_boltzmann`.
* `air_parameter`, `sun_parameter`: the numbers ℓ|∇T|/T of the examples.
* `critical_density`: 2181–2182 per cm³ for CO.
* `excitation_at_critical`: with ln 2 bounded, T_ex at n = n_cr is between 5.70 and 5.71 K.
* `entropy_production`: 44.4 W/(K m³) in copper.

One experimental axiom: the CN excitation temperature in diffuse clouds, 2.725 ± 0.015 K (arXiv:2409.18270,
published bar). `cmb_within_error_bar` compares it with the FIRAS temperature 2.7255 K;
`gas_temperature_excluded` shows that it is not the kinetic temperature (≥ 20 K) of the gas.
The rate coefficients of CO are typical literature values used as inputs.
-/

namespace WikiPhysics.LocalThermodynamicEquilibrium

noncomputable section

open Real

theorem two_level_solution (N1 N2 n q A b : ℝ) (h1 : N1 ≠ 0) (hn : 0 < n) (hq : 0 < q) (hA : 0 ≤ A)
    (h : N1 * (n * (b * q)) = N2 * (n * q + A)) : N2 / N1 = b / (1 + A / q / n) := by
  have hnq : 0 < n * q := mul_pos hn hq
  have hs : 0 < n * q + A := by linarith
  have e : 1 + A / q / n = (n * q + A) / (n * q) := by
    rw [add_div, div_self hnq.ne', div_div, mul_comm q n]
  rw [e, div_div_eq_mul_div, div_eq_div_iff h1 hs.ne']
  linarith

theorem two_level_below_boltzmann (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) : b / (1 + r) ≤ b :=
  div_le_self hb (by linarith)

theorem air_parameter :
    (2.2e-7 : ℝ) < 6.7e-8 * 1000 / 300 ∧ (6.7e-8 : ℝ) * 1000 / 300 < 2.3e-7 := by
  constructor <;> norm_num

theorem sun_parameter :
    (4.5e-4 : ℝ) < 1.57e7 / 6.957e8 * 0.02 ∧ (1.57e7 : ℝ) / 6.957e8 * 0.02 < 4.6e-4 ∧
      (4.6e-4 : ℝ) / 1.57e7 < 1e-10 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem critical_density : (2181 : ℝ) < 7.2e-8 / 3.3e-11 ∧ (7.2e-8 : ℝ) / 3.3e-11 < 2182 := by
  constructor <;> norm_num

theorem excitation_at_critical :
    (5.70 : ℝ) < 1 / (1 / 20 + Real.log (1 + 1) / 5.532) ∧
      1 / (1 / 20 + Real.log (1 + 1) / 5.532) < 5.71 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  have l : (0.12529 : ℝ) < Real.log 2 / 5.532 := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  have u : Real.log 2 / 5.532 < (0.12531 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]; linarith
  generalize Real.log 2 / 5.532 = y at l u ⊢
  have p : (0 : ℝ) < 1 / 20 + y := by linarith
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem entropy_production :
    (44.4 : ℝ) < 400 * 100 ^ 2 / 300 ^ 2 ∧ (400 : ℝ) * 100 ^ 2 / 300 ^ 2 < 44.5 := by
  constructor <;> norm_num

/-- excitation temperature of interstellar CN, in kelvin -/
axiom TCN : ℝ
/-- 2.725 ± 0.015 K -/
axiom TCN_bar : |TCN - 2.725| ≤ 0.015

theorem cmb_within_error_bar : |(2.7255 : ℝ) - 2.725| ≤ 0.015 := by
  rw [abs_le]; constructor <;> norm_num

theorem gas_temperature_excluded (T : ℝ) (hT : 20 ≤ T) : TCN ≠ T := by
  intro h
  have b := (abs_le.mp TCN_bar).2
  rw [h] at b
  linarith

end

end WikiPhysics.LocalThermodynamicEquilibrium
