import WikiPhysics.Basic

/-!
# Shockley–Queisser limit (גבול שוקלי–קוויסר)

Exact statements:
* `three_colours`: the toy spectrum; `open_circuit`: `J = 0` at `V = V_c ln(J_sc/J₀ + 1)`;
* `max_power_condition`: the derivative of `V (J_sc - J₀(e^{V/V_c} - 1))`.

Experiment (axioms; confirmed one-sun efficiencies, Solar cell efficiency tables version 64, 2024, published bars):
* `eta_Si` 27.3 ± 0.4 %, `eta_GaAs` 29.1 ± 0.6 %.
* `silicon_below_limit`, `gaas_below_limit`: both are below 33.1 %. The limit itself (33.16 % at 1.34 eV for the AM1.5
  spectrum) is a **quoted** result of published numerical integrations; it is not derived in this file.
* `ultimate_only_outside_error_bar`: the cells are far below the 44 % that spectrum losses alone would allow.

Worked numbers: `voc` (1.08 V from the ratio 314/1.7e-16), concentration by 100, energy budget. The two currents come
from a numerical integration of the Planck law that is not checked here.
* `max_power_point`: (1+v)e^v = e^{v_oc} is the same as v = v_oc − ln(1+v); `fill_factor`, `heating`, `planck_terms`.
-/

namespace WikiPhysics.ShockleyQueisser

noncomputable section

open Real

theorem three_colours : (100 * 1 + 100 * 2 + 100 * 3 : ℝ) = 600 ∧ (300 * 1 / 600 : ℝ) = 0.5 ∧
    (0.66 : ℝ) < 200 * 2 / 600 ∧ (200 * 2 / 600 : ℝ) < (0.67 : ℝ) ∧
    (0.83 : ℝ) < (100 * 3 + 200 * 1) / 600 := by norm_num

theorem open_circuit (Jsc J₀ Vc : ℝ) (h0 : 0 < J₀) (hs : 0 ≤ Jsc) (hV : Vc ≠ 0) :
    Jsc - J₀ * (exp (Vc * log (Jsc / J₀ + 1) / Vc) - 1) = 0 := by
  have h1 : Vc * log (Jsc / J₀ + 1) / Vc = log (Jsc / J₀ + 1) := by field_simp
  have h2 : 0 < Jsc / J₀ + 1 := by positivity
  rw [h1, exp_log h2]
  field_simp
  ring

theorem max_power_condition (Jsc J₀ k V : ℝ) :
    HasDerivAt (fun V => V * (Jsc - J₀ * (exp (k * V) - 1)))
      (Jsc - J₀ * (exp (k * V) - 1) - V * (J₀ * (k * exp (k * V)))) V := by
  have h0 : HasDerivAt (fun V : ℝ => k * V) k V := by simpa using (hasDerivAt_id V).const_mul k
  have h1 := ((h0.exp.sub_const 1).const_mul J₀).const_sub Jsc
  convert (hasDerivAt_id V).mul h1 using 1
  simp only [id]
  ring

/-! ## Record cells -/

/-- per cent -/
axiom eta_Si : ℝ
axiom eta_Si_bar : (pm 27.3 0.4).mem eta_Si
axiom eta_GaAs : ℝ
axiom eta_GaAs_bar : (pm 29.1 0.6).mem eta_GaAs

theorem silicon_below_limit : eta_Si < 33.1 := by
  have h : eta_Si ≤ (27.3 + 0.4 : ℝ) := eta_Si_bar.2
  linarith [show (27.3 + 0.4 : ℝ) < 33.1 by norm_num]

theorem gaas_below_limit : eta_GaAs < 33.1 := by
  have h : eta_GaAs ≤ (29.1 + 0.6 : ℝ) := eta_GaAs_bar.2
  linarith [show (29.1 + 0.6 : ℝ) < 33.1 by norm_num]

theorem ultimate_only_outside_error_bar : eta_Si + 14 < 44 ∧ eta_GaAs + 14 < 44 := by
  have h1 : eta_Si ≤ (27.3 + 0.4 : ℝ) := eta_Si_bar.2
  have h2 : eta_GaAs ≤ (29.1 + 0.6 : ℝ) := eta_GaAs_bar.2
  constructor <;> linarith [show (27.3 + 0.4 : ℝ) < 28 by norm_num, show (29.1 + 0.6 : ℝ) < 30 by norm_num]

/-! ## Worked numbers -/

/-- `ln 100 = 2 ln 10` lies between 4.5 and 4.7, so 100 suns add about 0.12 V -/
theorem hundred_suns : (0.115 : ℝ) < 0.0257 * (6 * log 2 + log (100 / 64)) := by
  have l1 := Real.log_two_gt_d9
  have h : (1 : ℝ) - (100 / 64 : ℝ)⁻¹ ≤ log (100 / 64) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  norm_num at h
  linarith

theorem log_split : log (2 ^ 6 * (100 / 64)) = 6 * log 2 + log (100 / 64) ∧ (2 ^ 6 * (100 / 64) : ℝ) = 100 := by
  constructor
  · rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  · norm_num

/-- fill factor and efficiency -/
theorem efficiency : (300 : ℝ) < 0.89 * 314 * 1.08 ∧ (0.89 * 314 * 1.08 : ℝ) < (303 : ℝ) := by norm_num

theorem budget : (33 + 25 + 12 + 30 : ℝ) = 100 := by norm_num

theorem carnot_sun : (0.94 : ℝ) < 1 - 300 / 5778 ∧ (1 - 300 / 5778 : ℝ) < (0.95 : ℝ) := by norm_num

theorem max_power_point (v voc : ℝ) (h : 0 < 1 + v) : (1 + v) * exp v = exp voc ↔ v = voc - log (1 + v) := by
  constructor
  · intro e
    have := congrArg log e
    rw [log_mul h.ne' (exp_pos v).ne', log_exp, log_exp] at this
    linarith
  · intro e
    have k : voc = log (1 + v) + v := by linarith
    rw [k, exp_add, exp_log h]
theorem fill_factor : |(38.39 / 42.06 * (38.39 / 39.39) : ℝ) - 0.8896| < 0.001 ∧ |(38.39 * 0.0257 : ℝ) - 0.987| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)
theorem heating : |((1.08 - 1.34 - 3 * 0.0257) / 298 * 1000 : ℝ) + 1.13| < 0.01 := by rw [abs_lt]; constructor <;> norm_num
theorem planck_terms : |(2.2 ^ 2 + 2 * 2.2 + 2 : ℝ) - 11.24| < 0.001 ∧ |(2.2 * 1.295 / 6.494 : ℝ) - 0.4387| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.ShockleyQueisser
