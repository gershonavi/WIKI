import WikiPhysics.Basic

/-!
# Pyrometer (פירומטר)

Exact statements:
* `true_temperature`: `log ε - c₂/(λT) = -c₂/(λT_b)` gives `1/T = 1/T_b + (λ/c₂) log ε`;
* `sensitivity`: the derivative of `-c₂/(λT)` is `c₂/(λT²)`;
* `gray_ratio`: an emissivity common to two wavelengths drops out of the ratio;
* `cavity`: the geometric series for the emissivity of a hole;
* `second_radiation_constant`: hc/k_B = 14387.7 µm K from the exact SI constants;
* the worked numbers.

Experiment (axioms):
* `T_W`, tungsten filament at 2000 K, from the standard tables (Jones and Langmuir), brightness temperature 1857 K and emissivity 0.435
  at 0.665 µm. The three numbers are quoted from memory and the bar, ±10 K, is OURS.
  `tungsten_within_error_bar`: the formula turns 1857 K and 0.435 into a temperature inside the bar, and
  `uncorrected_outside_error_bar`: 1857 K itself is outside.

Not checked: Planck's law, the error curves of the figure, the accuracy figures of instruments.
-/

namespace WikiPhysics.PyrometerBasics

noncomputable section

open Real

theorem true_temperature (c l T Tb eps : ℝ) (hc : c ≠ 0) (hl : l ≠ 0) (hT : T ≠ 0) (hTb : Tb ≠ 0)
    (h : log eps - c / (l * T) = -(c / (l * Tb))) : 1 / T = 1 / Tb + l / c * log eps := by
  have h1 : log eps = c / (l * T) - c / (l * Tb) := by linarith
  rw [h1]
  field_simp
  ring

theorem sensitivity (c l T : ℝ) (hl : l ≠ 0) (hT : T ≠ 0) : HasDerivAt (fun T => -(c / l) * T⁻¹) (c / (l * T ^ 2)) T := by
  convert (hasDerivAt_inv hT).const_mul (-(c / l)) using 1
  field_simp

theorem gray_ratio (e a b : ℝ) (he : e ≠ 0) : e * a / (e * b) = a / b := mul_div_mul_left a b he

theorem cavity (e f : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    ∑' k : ℕ, e * ((1 - e) * (1 - f)) ^ k = e / (1 - (1 - e) * (1 - f)) := by
  have h0 : 0 ≤ (1 - e) * (1 - f) := mul_nonneg (by linarith) (by linarith)
  have h1 : (1 - e) * (1 - f) < 1 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) hf]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]

theorem cavity_example : (0.98 : ℝ) < 0.5 / (1 - (1 - 0.5) * (1 - 0.02)) ∧ (0.5 : ℝ) / (1 - (1 - 0.5) * (1 - 0.02)) < 0.981 := by
  constructor <;> norm_num

theorem second_radiation_constant : (14387.7 : ℝ) < h * c / kB * 1e6 ∧ h * c / kB * 1e6 < (14387.8 : ℝ) := by
  unfold h c kB
  constructor <;> norm_num

/-- `log 100 = 2 log 10`; here with the rounded 4.605 -/
theorem gold_example : (1852 : ℝ) < 1 / (1 / 1337.3 - 0.65 * 4.605 / 14388) ∧ 1 / (1 / 1337.3 - 0.65 * 4.605 / 14388) < (1854 : ℝ) := by
  constructor <;> norm_num

theorem sensitivities : (0.067 : ℝ) < 0.65 * 1500 / 14388 ∧ (0.65 : ℝ) * 1500 / 14388 < 0.068 ∧
    (0.95 : ℝ) * 1.05 / (1.05 - 0.95) = 9.975 ∧ (1.03 : ℝ) < 9.975 * 1500 / 14388 ∧ (9.975 : ℝ) * 1500 / 14388 < 1.05 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Tungsten -/

/-- `0.435⁵ ≈ 2⁻⁶` gives a sharp value of the logarithm -/
theorem log_eps : (-0.8325 : ℝ) < log 0.435 ∧ log 0.435 < (-0.8323 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have e : 5 * log (0.435 : ℝ) + 6 * log 2 = log (0.435 ^ 5 * 2 ^ 6) := by
    rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow]; norm_num
  have u : log (0.435 ^ 5 * 2 ^ 6 : ℝ) ≤ 0.435 ^ 5 * 2 ^ 6 - 1 := log_le_sub_one_of_pos (by norm_num)
  have l : 1 - (0.435 ^ 5 * 2 ^ 6 : ℝ)⁻¹ ≤ log (0.435 ^ 5 * 2 ^ 6 : ℝ) := one_sub_inv_le_log_of_pos (by norm_num)
  rw [← e] at u l
  norm_num at u l h1 h2 ⊢
  constructor <;> linarith

/-- temperature deduced from brightness temperature 1857 K, emissivity 0.435, wavelength 0.665 µm -/
def deduced : ℝ := 1 / (1 / 1857 + 0.665 / 14388 * log 0.435)

theorem deduced_value : (1999 : ℝ) < deduced ∧ deduced < (2001 : ℝ) := by
  have k := log_eps
  have a : (0 : ℝ) < 1 / 1857 + 0.665 / 14388 * log 0.435 := by
    have : (0 : ℝ) < 1 / 1857 + 0.665 / 14388 * (-0.8325) := by norm_num
    nlinarith [k.1]
  have b1 : 1 / 1857 + 0.665 / 14388 * log 0.435 < 1 / 1999 := by
    have : (1 : ℝ) / 1857 + 0.665 / 14388 * (-0.8323) < 1 / 1999 := by norm_num
    nlinarith [k.2]
  have b2 : 1 / 2001 < 1 / 1857 + 0.665 / 14388 * log 0.435 := by
    have : (1 : ℝ) / 2001 < 1 / 1857 + 0.665 / 14388 * (-0.8325) := by norm_num
    nlinarith [k.1]
  unfold deduced
  constructor
  · rw [lt_div_iff₀ a]; linarith
  · rw [div_lt_iff₀ a]; linarith

axiom T_W : ℝ
axiom T_W_bar : (pm 2000 10).mem T_W

theorem tungsten_within_error_bar : (pm 2000 10).mem deduced := by
  have k := deduced_value
  constructor
  · show (2000 - 10 : ℝ) ≤ deduced
    linarith [k.1]
  · show deduced ≤ (2000 + 10 : ℝ)
    linarith [k.2]

theorem uncorrected_outside_error_bar : (130 : ℝ) < T_W - 1857 := by
  have h1 : (2000 - 10 : ℝ) ≤ T_W := T_W_bar.1
  linarith

end

end WikiPhysics.PyrometerBasics
