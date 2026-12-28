import WikiPhysics.Basic

/-!
# Radiative forcing (כפייה קרינתית)

Exact statements:
* `doubling`: with `F(C) = k ln(C/C₀)` every doubling of `C` adds `k ln 2`;
* `edge`: an exponential band edge `κ₀ e^{-x/w}` reaches optical depth one at `x = w ln(C κ₀)`;
* `planck_response`: the derivative of `σT⁴` is `4σT³`.

Assessment (one axiom):
* `F_CO2` with `F_CO2_bar`: effective radiative forcing of CO₂, 1750–2019, 2.16 W/m² (IPCC AR6, Annex III), with the
  5–95 % uncertainty of 12 % given in the supplement of chapter 7, i.e. ±0.26. It is an assessed value from models and
  spectroscopy, not a direct measurement.
* `log_law_within_error_bar`: `5.35 ln(409.9/278.3)` is inside. The coefficient 5.35 (Myhre et al. 1998) is an input.

Worked numbers: energy balance, no-feedback warming of about 1 K for a doubling, feedback example.
-/

namespace WikiPhysics.RadiativeForcing

noncomputable section

open Real

theorem doubling (k C C₀ : ℝ) (hC : 0 < C) (h0 : 0 < C₀) : k * log (2 * C / C₀) = k * log (C / C₀) + k * log 2 := by
  have e : 2 * C / C₀ = 2 * (C / C₀) := by ring
  rw [e, Real.log_mul (by norm_num) (div_pos hC h0).ne']
  ring

theorem edge (C κ w : ℝ) (hC : 0 < C) (hκ : 0 < κ) (hw : w ≠ 0) :
    C * (κ * exp (-(w * log (C * κ)) / w)) = 1 := by
  have e : -(w * log (C * κ)) / w = -log (C * κ) := by field_simp
  have hp : 0 < C * κ := mul_pos hC hκ
  rw [e, exp_neg, exp_log hp, ← mul_assoc]
  exact mul_inv_cancel₀ hp.ne'

theorem planck_response (s T : ℝ) : HasDerivAt (fun T => s * T ^ 4) (4 * s * T ^ 3) T := by
  have h := (hasDerivAt_pow 4 T).const_mul s
  convert h using 1
  norm_num
  ring

/-! ## Carbon dioxide -/

/-- W/m² -/
axiom F_CO2 : ℝ
axiom F_CO2_bar : (pm 2.16 0.26).mem F_CO2

def F_log : ℝ := 5.35 * log (409.9 / 278.3)

/-- with `x = 409.9/278.3`: `2 log x = log 2 + log (x²/2)`, and `1 - 1/u ≤ log u ≤ u - 1` for `u = x²/2` -/
theorem F_log_bounds : (1.98 : ℝ) < F_log ∧ F_log < (2.15 : ℝ) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have key : ∀ x : ℝ, 0 < x → 2 * log x = log 2 + log (x ^ 2 / 2) := by
    intro x hx
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have e := key (409.9 / 278.3) (by norm_num)
  have hu : (0 : ℝ) < (409.9 / 278.3) ^ 2 / 2 := by positivity
  have u1 := Real.one_sub_inv_le_log_of_pos hu
  have u2 := Real.log_le_sub_one_of_pos hu
  have n1 : (0.078 : ℝ) < 1 - ((409.9 / 278.3) ^ 2 / 2)⁻¹ := by norm_num
  have n2 : ((409.9 / 278.3) ^ 2 / 2 - 1 : ℝ) < 0.085 := by norm_num
  unfold F_log
  constructor <;> linarith

theorem log_law_within_error_bar : (pm 2.16 0.26).mem F_log := by
  obtain ⟨h1, h2⟩ := F_log_bounds
  constructor
  · show (2.16 - 0.26 : ℝ) ≤ F_log
    linarith [show (2.16 - 0.26 : ℝ) < 1.98 by norm_num]
  · show F_log ≤ (2.16 + 0.26 : ℝ)
    linarith [show (2.15 : ℝ) < 2.16 + 0.26 by norm_num]

theorem no_forcing_outside_error_bar : 0 < F_CO2 := by
  have h : (2.16 - 0.26 : ℝ) ≤ F_CO2 := F_CO2_bar.1
  linarith [show (0 : ℝ) < 2.16 - 0.26 by norm_num]

theorem doubling_value : (3.70 : ℝ) < 5.35 * log 2 ∧ 5.35 * log 2 < (3.71 : ℝ) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor <;> linarith

/-! ## Worked numbers -/

theorem absorbed : (238 : ℝ) < 1361 / 4 * 0.7 ∧ (1361 / 4 * 0.7 : ℝ) < (238.2 : ℝ) := by norm_num

theorem no_feedback : (3.76 : ℝ) < 4 * 5.670374e-8 * 255 ^ 3 ∧ (4 * 5.670374e-8 * 255 ^ 3 : ℝ) < (3.77 : ℝ) ∧
    (0.98 : ℝ) < 3.71 / 3.76 ∧ (3.71 / 3.76 : ℝ) < 1 := by norm_num

theorem feedback : (2.9 : ℝ) < 3.71 / (3.76 - 2.5) ∧ (3.71 / (3.76 - 2.5) : ℝ) < (3.0 : ℝ) := by norm_num

end

end WikiPhysics.RadiativeForcing
