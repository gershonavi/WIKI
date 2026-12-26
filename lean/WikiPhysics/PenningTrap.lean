import WikiPhysics.Basic

/-!
# Penning trap (מלכודת פנינג)

* **Measured values (axioms).**
  - `alpha`: CODATA 2022 fine-structure constant `7.2973525643(11) × 10⁻³` (published bar).
  - `ae_meas`: the electron magnetic-moment anomaly `a_e = (g − 2)/2 = 0.00115965218059(13)`,
    measured with a single electron in a Penning trap (Fan et al., 2023; quoted from memory),
    with its published bar.
  - `m_p`: CODATA 2022 proton mass `1.67262192595(52) × 10⁻²⁷ kg` (published bar).
* **Theory vs experiment.** QED gives `a_e = Σ Aₙ (α/π)ⁿ` with `A₁ = 1/2`,
  `A₂ = −0.328478965579`, `A₃ = 1.181241456587` (coefficients from the literature, quoted from
  memory).
  - `three_loop_within_error_bar`: the series through three loops lies within `10⁻¹⁰` of the
    measured value (difference between `5.0 × 10⁻¹¹` and `5.1 × 10⁻¹¹`). The band `10⁻¹⁰` is **ours**:
    it is the size of the omitted four-loop term, `A₄ (α/π)⁴ ≈ −5.6 × 10⁻¹¹`, not an experimental bar.
  - `two_loop_outside_error_bar`: through two loops the series misses by more than `1.47 × 10⁻⁸`;
    `schwinger_outside_error_bar`: Schwinger's `α/2π` alone misses by more than `1.75 × 10⁻⁶`.
* **Exact algebra.** With `ω± = ω_c/2 ± s`, `s² = ω_c²/4 − ω_z²/2`: `radial_sum` (`ω₊ + ω₋ = ω_c`),
  `radial_product` (`ω₊ω₋ = ω_z²/2`) and `invariance_theorem` (`ω₊² + ω₋² + ω_z² = ω_c²`).
* **Numbers.** The proton cyclotron frequency in 5 T, `eB/(2π m_p) ∈ (76.22, 76.23) MHz`; the
  electron cyclotron frequency in 5.36 T, `∈ (150.03, 150.05) GHz`; the stability limit
  `e B² d²/(2 m_p) ∈ (29.9, 30.0) kV` for `d = 5 mm`.
* **Not checked.** The derivation of the quadrupole potential and of the equations of motion,
  the QED coefficients themselves, hadronic and weak contributions, and the cooling and
  detection methods.
-/

namespace WikiPhysics.PenningTrap
open WikiPhysics

noncomputable section

axiom alpha : ℝ
axiom alpha_bar : (pm 7.2973525643e-3 0.0000000011e-3).mem alpha
axiom ae_meas : ℝ
axiom ae_meas_bar : (pm 0.00115965218059 0.00000000000013).mem ae_meas
axiom m_p : ℝ
axiom m_p_bar : (pm 1.67262192595e-27 0.00000000052e-27).mem m_p

/-- `x = α/π`. -/
def xq : ℝ := alpha / Real.pi

lemma xq_bounds : 0.0023228194638 < xq ∧ xq < 0.0023228194646 := by
  obtain ⟨a1, a2⟩ := alpha_bar
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold xq
  constructor
  · rw [lt_div_iff₀ hpi]; nlinarith
  · rw [div_lt_iff₀ hpi]; nlinarith

/-- QED series through two loops, `A₂ = −0.328478965579`. -/
def series2 : ℝ := xq / 2 + (-0.328478965579) * xq ^ 2
/-- QED series through three loops, `A₃ = 1.181241456587`. -/
def series3 : ℝ := xq / 2 + (-0.328478965579) * xq ^ 2 + 1.181241456587 * xq ^ 3

lemma pow_bounds : (0.0023228194638 : ℝ) ^ 2 < xq ^ 2 ∧ xq ^ 2 < (0.0023228194646 : ℝ) ^ 2 ∧
    (0.0023228194638 : ℝ) ^ 3 < xq ^ 3 ∧ xq ^ 3 < (0.0023228194646 : ℝ) ^ 3 := by
  obtain ⟨x1, x2⟩ := xq_bounds
  refine ⟨pow_lt_pow_left₀ x1 (by norm_num) (by norm_num), pow_lt_pow_left₀ x2 (by linarith) (by norm_num),
    pow_lt_pow_left₀ x1 (by norm_num) (by norm_num), pow_lt_pow_left₀ x2 (by linarith) (by norm_num)⟩

theorem three_loop_within_error_bar : |series3 - ae_meas| < 1e-10 := by
  obtain ⟨x1, x2⟩ := xq_bounds
  obtain ⟨q1, q2, c1, c2⟩ := pow_bounds
  obtain ⟨m1, m2⟩ := ae_meas_bar
  unfold series3
  rw [abs_lt]
  constructor <;> linarith

theorem two_loop_outside_error_bar : 1.47e-8 < ae_meas - series2 := by
  obtain ⟨x1, x2⟩ := xq_bounds
  obtain ⟨q1, q2, _, _⟩ := pow_bounds
  obtain ⟨m1, m2⟩ := ae_meas_bar
  unfold series2
  linarith

theorem schwinger_outside_error_bar : 1.75e-6 < xq / 2 - ae_meas := by
  obtain ⟨x1, x2⟩ := xq_bounds
  obtain ⟨m1, m2⟩ := ae_meas_bar
  linarith

/-! ## Trap eigenfrequencies -/

theorem radial_sum (wc s : ℝ) : (wc / 2 + s) + (wc / 2 - s) = wc := by ring

theorem radial_product (wc wz s : ℝ) (hs : s ^ 2 = wc ^ 2 / 4 - wz ^ 2 / 2) :
    (wc / 2 + s) * (wc / 2 - s) = wz ^ 2 / 2 := by
  have : (wc / 2 + s) * (wc / 2 - s) = wc ^ 2 / 4 - s ^ 2 := by ring
  rw [this, hs]; ring

theorem invariance_theorem (wc wz s : ℝ) (hs : s ^ 2 = wc ^ 2 / 4 - wz ^ 2 / 2) :
    (wc / 2 + s) ^ 2 + (wc / 2 - s) ^ 2 + wz ^ 2 = wc ^ 2 := by
  have : (wc / 2 + s) ^ 2 + (wc / 2 - s) ^ 2 + wz ^ 2 = wc ^ 2 / 2 + 2 * s ^ 2 + wz ^ 2 := by ring
  rw [this, hs]; ring

/-! ## Numbers -/

theorem proton_cyclotron :
    76.22e6 < e * 5 / (2 * Real.pi * m_p) ∧ e * 5 / (2 * Real.pi * m_p) < 76.23e6 := by
  obtain ⟨m1, m2⟩ := m_p_bar
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hm : 0 < m_p := by linarith
  have l1 : 3.141592 * m_p < Real.pi * m_p := mul_lt_mul_of_pos_right p1 hm
  have l2 : Real.pi * m_p < 3.141593 * m_p := mul_lt_mul_of_pos_right p2 hm
  have hpos : 0 < 2 * Real.pi * m_p := by positivity
  unfold e
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem electron_cyclotron :
    150.03e9 < e * 5.36 / (2 * Real.pi * m_e) ∧ e * 5.36 / (2 * Real.pi * m_e) < 150.05e9 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hm : 0 < m_e := by linarith
  have l1 : 3.141592 * m_e < Real.pi * m_e := mul_lt_mul_of_pos_right p1 hm
  have l2 : Real.pi * m_e < 3.141593 * m_e := mul_lt_mul_of_pos_right p2 hm
  have hpos : 0 < 2 * Real.pi * m_e := by positivity
  unfold e
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem stability_limit :
    29.9e3 < e * 5 ^ 2 * (5e-3) ^ 2 / (2 * m_p) ∧ e * 5 ^ 2 * (5e-3) ^ 2 / (2 * m_p) < 30.0e3 := by
  obtain ⟨m1, m2⟩ := m_p_bar
  have hpos : 0 < 2 * m_p := by linarith
  unfold e
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end

end WikiPhysics.PenningTrap
