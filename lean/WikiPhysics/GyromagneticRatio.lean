import WikiPhysics.Basic

/-!
# Gyromagnetic ratio

Checks for the Hebrew article "יחס גירומגנטי":

* a charged ring: `μ = I A = (qv/2πr) πr² = (q/2m)(mvr)`;
* Larmor precession: `μ B sin φ / (J sin φ) = (μ/J) B`;
* `γ̄ = γ/2π`: proton 42.5774–42.5775 MHz/T, carbon-13 10.708–10.709 MHz/T;
* electron: `|g_e| e/(4π m_e)` = 28.024–28.026 GHz/T; nuclear magneton `e/(4π m_p)` = 7.6225–7.6227 MHz/T;
* proton Larmor frequencies at 1.5 T and 11.74 T;
* the QED series for the anomaly `a_e = (|g| − 2)/2`: with each order the theory moves closer to
  the measured `a_e` (an axiom with its 2023 error bar): order 1 within 2 × 10⁻⁶, order 2 within
  2 × 10⁻⁸, order 3 within 6 × 10⁻¹¹;
* spin precession versus cyclotron frequency: `(g e B/2m)/(e B/m) = g/2`.
-/

namespace WikiPhysics.GyromagneticRatio

open WikiPhysics

theorem ring_moment (q v r m : ℝ) (hr : r ≠ 0) (hm : m ≠ 0) :
    q * v / (2 * Real.pi * r) * (Real.pi * r ^ 2) = q / (2 * m) * (m * v * r) := by
  have := Real.pi_pos.ne'
  field_simp <;> ring

theorem larmor (μ B J s : ℝ) (hJ : J ≠ 0) (hs : s ≠ 0) : μ * B * s / (J * s) = μ / J * B := by
  field_simp

theorem spin_over_cyclotron (g e B m : ℝ) (he : e ≠ 0) (hB : B ≠ 0) (hm : m ≠ 0) :
    (g * e * B / (2 * m)) / (e * B / m) = g / 2 := by
  field_simp <;> ring

/-- Proton, `γ̄_p = γ_p/2π` in Hz/T. -/
theorem proton_bar : (42.5774e6 : ℝ) < 2.6752218708e8 / (2 * Real.pi) ∧
    2.6752218708e8 / (2 * Real.pi) < (42.5775e6 : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem carbon13_bar : (10.708e6 : ℝ) < 6.72828e7 / (2 * Real.pi) ∧
    6.72828e7 / (2 * Real.pi) < (10.709e6 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Electron and proton masses, CODATA 2022 (kg). -/
def me : ℝ := 9.1093837139e-31
def mp : ℝ := 1.67262192595e-27

/-- Electron: `|g_e| e/(4π m_e)` in Hz/T. -/
theorem electron_bar : (28.024e9 : ℝ) < 2.00231930436 * e / (4 * Real.pi * me) ∧
    2.00231930436 * e / (4 * Real.pi * me) < (28.026e9 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  unfold e me
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Nuclear magneton over `h`: `e/(4π m_p)` in Hz/T. -/
theorem nuclear_magneton_bar : (7.6225e6 : ℝ) < e / (4 * Real.pi * mp) ∧
    e / (4 * Real.pi * mp) < (7.6227e6 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  unfold e mp
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem mri_15 : (63.86 : ℝ) < 42.577478 * 1.5 ∧ (42.577478 : ℝ) * 1.5 < 63.87 := by norm_num

theorem nmr_500 : (499.8 : ℝ) < 42.577478 * 11.74 ∧ (42.577478 : ℝ) * 11.74 < 499.9 := by norm_num

/-! ### The electron anomaly -/

/-- Measured `a_e` (Fan et al. 2023). -/
axiom ae_meas : ℝ
axiom ae_meas_bar : (pm 0.00115965218059 0.00000000000013).mem ae_meas

/-- `α/π` with `α = 1/137.035999177`. -/
noncomputable def x : ℝ := 1 / 137.035999177 / Real.pi

theorem x_bounds : (0.0023228194641953 : ℝ) < x ∧ x < (0.0023228194641954 : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp := Real.pi_pos
  unfold x
  rw [div_div]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Bounds on `x`, `x²`, `x³` (the QED partial sums are linear in these). -/
theorem x_pows : (0.0023228194641953 : ℝ) < x ∧ x < 0.0023228194641954 ∧
    (0.0023228194641953 : ℝ) ^ 2 < x ^ 2 ∧ x ^ 2 < (0.0023228194641954 : ℝ) ^ 2 ∧
    (0.0023228194641953 : ℝ) ^ 3 < x ^ 3 ∧ x ^ 3 < (0.0023228194641954 : ℝ) ^ 3 := by
  obtain ⟨b1, b2⟩ := x_bounds
  have hx : (0 : ℝ) ≤ 0.0023228194641953 := by norm_num
  have hx' : (0 : ℝ) ≤ x := by linarith
  exact ⟨b1, b2, pow_lt_pow_left₀ b1 hx (by norm_num), pow_lt_pow_left₀ b2 hx' (by norm_num),
    pow_lt_pow_left₀ b1 hx (by norm_num), pow_lt_pow_left₀ b2 hx' (by norm_num)⟩

theorem order1 (a : ℝ) (ha : (pm 0.00115965218059 0.00000000000013).mem a) :
    |x / 2 - a| < (2e-6 : ℝ) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨b1, b2, -, -, -, -⟩ := x_pows
  simp only [pm] at h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem order2 (a : ℝ) (ha : (pm 0.00115965218059 0.00000000000013).mem a) :
    |x / 2 - 0.328478965579 * x ^ 2 - a| < (2e-8 : ℝ) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨b1, b2, c1, c2, -, -⟩ := x_pows
  simp only [pm] at h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem order3 (a : ℝ) (ha : (pm 0.00115965218059 0.00000000000013).mem a) :
    |x / 2 - 0.328478965579 * x ^ 2 + 1.181241456 * x ^ 3 - a| < (6e-11 : ℝ) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨b1, b2, c1, c2, d1, d2⟩ := x_pows
  simp only [pm] at h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem order3_meas : |x / 2 - 0.328478965579 * x ^ 2 + 1.181241456 * x ^ 3 - ae_meas| < (6e-11 : ℝ) :=
  order3 ae_meas ae_meas_bar

end WikiPhysics.GyromagneticRatio
