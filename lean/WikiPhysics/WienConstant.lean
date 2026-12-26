import WikiPhysics.Basic

/-!
# Wien's displacement constant (קבוע וין)

* **The constant is exact.** Since 2019 `h`, `c` and `k_B` are exact, so `b = hc/(k_B x)` with
  `x` the root of `5(1 − e^{−x}) = x` is an exact number; CODATA lists
  `b = 2.897 771 955… × 10⁻³ m·K` and `b' = 5.878 925 757… × 10¹⁰ Hz/K` (no uncertainty).
  There is therefore **no experimental axiom for b**.
* **Root location.** `wavelength_root_exists` proves (sign change + intermediate value theorem)
  that `5(1 − e^{−x}) = x` has a root in (4.965, 4.9652); `frequency_root_exists` does the same
  for `3(1 − e^{−x}) = x` in (2.82, 2.823). The exponentials are bounded with `1 + y ≤ e^y`,
  `e^y (1 − y) ≤ 1` and Mathlib's nine-digit bounds on `e`. Uniqueness of the positive root is not
  proved here.
* **Consistency with CODATA.** For every `x` in (4.965, 4.9652), `hc/(k_B x)` lies in
  (2.89772, 2.89784) × 10⁻³ m·K, an interval that contains the CODATA value
  (`codata_b_within_derived_interval`); likewise `k_B x'/h` for `x'` in (2.82, 2.823) brackets the
  CODATA `b'`. This is a check of our arithmetic, not a measurement.
* **Measured input (published bar).** The CMB temperature `T₀ = 2.72548 ± 0.00057 K`
  (Fixsen 2009). Theorems: `λ_max = b/T₀ ∈ (1.0630, 1.0635) mm` and
  `ν_max = b' T₀ ∈ (160.19, 160.27) GHz`. These propagate the bar; they do not test Planck's law.
* **Other arithmetic.** The Sun (`T = 5772 K`, the IAU nominal value, as a definition):
  `λ_max ≈ 502.0 nm` and `c/ν_max ≈ 883.5 nm`; the iteration step `x₁ = 5(1 − e^{−5})`.
-/

namespace WikiPhysics.WienConstant
open WikiPhysics

noncomputable section

/-! ## Exponential bounds -/

lemma exp_mul_one_sub_le (y : ℝ) : Real.exp y * (1 - y) ≤ 1 := by
  have h1 := Real.add_one_le_exp (-y)
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
  nlinarith

lemma exp5_bounds : (148.4131 : ℝ) < Real.exp 5 ∧ Real.exp 5 < 148.4132 := by
  have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have l : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) e1.le 5
  have u : Real.exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le e2.le 5
  constructor
  · have : (148.4131 : ℝ) < 2.7182818283 ^ 5 := by norm_num
    linarith
  · have : (2.7182818286 : ℝ) ^ 5 < 148.4132 := by norm_num
    linarith

lemma exp3_bounds : (20.0855 : ℝ) < Real.exp 3 ∧ Real.exp 3 < 20.0856 := by
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have l : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e1.le 3
  have u : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le e2.le 3
  constructor
  · have : (20.0855 : ℝ) < 2.7182818283 ^ 3 := by norm_num
    linarith
  · have : (2.7182818286 : ℝ) ^ 3 < 20.0856 := by norm_num
    linarith

/-! ## The wavelength equation 5(1 − e^{−x}) = x -/

def gW (x : ℝ) : ℝ := 5 * (1 - Real.exp (-x)) - x

theorem gW_left : 0 < gW 4.965 := by
  unfold gW
  rw [show (-4.965 : ℝ) = 0.035 - 5 by norm_num, Real.exp_sub]
  have hu := exp_mul_one_sub_le 0.035
  have h5 := exp5_bounds
  have hpos := Real.exp_pos 5
  have hq : Real.exp 0.035 / Real.exp 5 < 0.007 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  linarith

theorem gW_right : gW 4.9652 < 0 := by
  unfold gW
  rw [show (-4.9652 : ℝ) = 0.0348 - 5 by norm_num, Real.exp_sub]
  have hl := Real.add_one_le_exp 0.0348
  have h5 := exp5_bounds
  have hpos := Real.exp_pos 5
  have hq : 0.00696 < Real.exp 0.0348 / Real.exp 5 := by
    rw [lt_div_iff₀ hpos]; nlinarith
  linarith

theorem gW_continuous : Continuous gW := by
  show Continuous (fun x : ℝ => 5 * (1 - Real.exp (-x)) - x)
  first
    | fun_prop
    | exact (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).sub
        continuous_id

theorem wavelength_root_exists : ∃ x, 4.965 < x ∧ x < 4.9652 ∧ 5 * (1 - Real.exp (-x)) = x := by
  have hc : ContinuousOn gW (Set.Icc 4.965 4.9652) := gW_continuous.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Ioo (gW 4.9652) (gW 4.965) := ⟨gW_right, gW_left⟩
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Ioo' (by norm_num) hc h0
  refine ⟨x, hx1, hx2, ?_⟩
  unfold gW at hx
  linarith

/-- Second radiation constant c₂ = hc/k_B (exact), m·K. -/
def c2 : ℝ := h * c / kB

/-- CODATA's listed Wien wavelength constant, m·K (exact, truncated to 10 digits). -/
def bCODATA : ℝ := 2.897771955e-3

theorem b_interval (x : ℝ) (h1 : 4.965 < x) (h2 : x < 4.9652) :
    2.89772e-3 < c2 / x ∧ c2 / x < 2.89784e-3 := by
  have hx : 0 < x := by linarith
  unfold c2 h c kB
  constructor
  · rw [lt_div_iff₀ hx]; norm_num; nlinarith
  · rw [div_lt_iff₀ hx]; norm_num; nlinarith

theorem codata_b_within_derived_interval : 2.89772e-3 < bCODATA ∧ bCODATA < 2.89784e-3 := by
  unfold bCODATA; constructor <;> norm_num

/-- The root found above gives b inside the interval. -/
theorem b_from_root : ∃ x, 5 * (1 - Real.exp (-x)) = x ∧ 2.89772e-3 < c2 / x ∧ c2 / x < 2.89784e-3 := by
  obtain ⟨x, h1, h2, hx⟩ := wavelength_root_exists
  exact ⟨x, hx, b_interval x h1 h2⟩

/-- One step of the iteration x ↦ 5(1 − e^{−x}) from x₀ = 5 lands in (4.9663, 4.9664). -/
theorem iteration_step : 4.9663 < 5 * (1 - Real.exp (-5)) ∧ 5 * (1 - Real.exp (-5)) < 4.9664 := by
  have h5 := exp5_bounds
  have hpos := Real.exp_pos 5
  have hinv : Real.exp (-5) = 1 / Real.exp 5 := by rw [Real.exp_neg]; ring
  rw [hinv]
  have a1 : 1 / Real.exp 5 < 0.00674 := by rw [div_lt_iff₀ hpos]; nlinarith
  have a2 : 0.00672 < 1 / Real.exp 5 := by rw [lt_div_iff₀ hpos]; nlinarith
  constructor <;> linarith

/-! ## The frequency equation 3(1 − e^{−x}) = x -/

def gF (x : ℝ) : ℝ := 3 * (1 - Real.exp (-x)) - x

lemma exp018_upper : Real.exp 0.18 < 1.2023 := by
  have h : Real.exp 0.18 = Real.exp 0.045 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have hu := exp_mul_one_sub_le 0.045
  have hb : Real.exp 0.045 ≤ 1.04713 := by nlinarith
  have := pow_le_pow_left₀ (Real.exp_pos 0.045).le hb 4
  have : (1.04713 : ℝ) ^ 4 < 1.2023 := by norm_num
  linarith

lemma exp0177_lower : 1.1890 < Real.exp 0.177 := by
  have h : Real.exp 0.177 = Real.exp 0.04425 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have hl := Real.add_one_le_exp 0.04425
  have := pow_le_pow_left₀ (by norm_num) hl 4
  have : (1.1890 : ℝ) < (0.04425 + 1) ^ 4 := by norm_num
  linarith

theorem gF_left : 0 < gF 2.82 := by
  unfold gF
  rw [show (-2.82 : ℝ) = 0.18 - 3 by norm_num, Real.exp_sub]
  have hu := exp018_upper
  have h3 := exp3_bounds
  have hpos := Real.exp_pos 3
  have hq : Real.exp 0.18 / Real.exp 3 < 0.06 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  linarith

theorem gF_right : gF 2.823 < 0 := by
  unfold gF
  rw [show (-2.823 : ℝ) = 0.177 - 3 by norm_num, Real.exp_sub]
  have hl := exp0177_lower
  have h3 := exp3_bounds
  have hpos := Real.exp_pos 3
  have hq : 0.059 < Real.exp 0.177 / Real.exp 3 := by
    rw [lt_div_iff₀ hpos]; nlinarith
  linarith

theorem gF_continuous : Continuous gF := by
  show Continuous (fun x : ℝ => 3 * (1 - Real.exp (-x)) - x)
  first
    | fun_prop
    | exact (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).sub
        continuous_id

theorem frequency_root_exists : ∃ x, 2.82 < x ∧ x < 2.823 ∧ 3 * (1 - Real.exp (-x)) = x := by
  have hc : ContinuousOn gF (Set.Icc 2.82 2.823) := gF_continuous.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Ioo (gF 2.823) (gF 2.82) := ⟨gF_right, gF_left⟩
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Ioo' (by norm_num) hc h0
  refine ⟨x, hx1, hx2, ?_⟩
  unfold gF at hx
  linarith

/-- CODATA's Wien frequency constant, Hz/K. -/
def bFreqCODATA : ℝ := 5.878925757e10

theorem bfreq_bracket : kB * 2.82 / h < bFreqCODATA ∧ bFreqCODATA < kB * 2.823 / h := by
  unfold kB h bFreqCODATA
  constructor <;> norm_num

/-- The two peaks do not satisfy λ ν = c: for x' and x in the intervals, x'/x ∈ (0.5679, 0.5686). -/
theorem peak_ratio (x x' : ℝ) (h1 : 4.965 < x) (h2 : x < 4.9652) (h3 : 2.82 < x') (h4 : x' < 2.823) :
    0.5679 < x' / x ∧ x' / x < 0.5686 := by
  have hx : 0 < x := by linarith
  constructor
  · rw [lt_div_iff₀ hx]; nlinarith
  · rw [div_lt_iff₀ hx]; nlinarith

/-! ## Examples -/

/-- CMB temperature, K. -/
axiom T0 : ℝ
/-- Fixsen (2009): T₀ = 2.72548 ± 0.00057 K. -/
axiom T0_bar : (pm 2.72548 0.00057).mem T0

theorem cmb_peak_wavelength : 1.0630e-3 < bCODATA / T0 ∧ bCODATA / T0 < 1.0635e-3 := by
  have h1 : 2.72548 - 0.00057 ≤ T0 := T0_bar.1
  have h2 : T0 ≤ 2.72548 + 0.00057 := T0_bar.2
  have hT : 0 < T0 := by linarith
  unfold bCODATA
  constructor
  · rw [lt_div_iff₀ hT]; nlinarith
  · rw [div_lt_iff₀ hT]; nlinarith

theorem cmb_peak_frequency : 160.19e9 < bFreqCODATA * T0 ∧ bFreqCODATA * T0 < 160.27e9 := by
  have h1 : 2.72548 - 0.00057 ≤ T0 := T0_bar.1
  have h2 : T0 ≤ 2.72548 + 0.00057 := T0_bar.2
  unfold bFreqCODATA
  constructor <;> nlinarith

/-- The Sun, T = 5772 K: λ_max ≈ 502.0 nm. -/
theorem sun_peak_wavelength : 502.0e-9 < bCODATA / 5772 ∧ bCODATA / 5772 < 502.1e-9 := by
  unfold bCODATA; constructor <;> norm_num

/-- The Sun's frequency peak, converted to a wavelength c/ν_max ≈ 883.5 nm. -/
theorem sun_frequency_peak_as_wavelength :
    883.4e-9 < c / (bFreqCODATA * 5772) ∧ c / (bFreqCODATA * 5772) < 883.6e-9 := by
  unfold c bFreqCODATA; constructor <;> norm_num

/-- The human body, T = 310 K: λ_max ≈ 9.35 μm. -/
theorem body_peak : 9.34e-6 < bCODATA / 310 ∧ bCODATA / 310 < 9.35e-6 := by
  unfold bCODATA; constructor <;> norm_num

end

end WikiPhysics.WienConstant
