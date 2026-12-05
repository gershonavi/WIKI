import WikiPhysics.Basic

/-!
# Minimal Supersymmetric Standard Model (המודל הסטנדרטי העל-סימטרי המינימלי)

* One-loop running α_i⁻¹(μ) = α_i⁻¹(M_Z) − (b_i/2π) ln(μ/M_Z). The three couplings meet at
  one point iff (α₃⁻¹ − α₂⁻¹)/(α₂⁻¹ − α₁⁻¹) = (b₃ − b₂)/(b₂ − b₁).
  MSSM (b = 33/5, 1, −3): 5/7. Standard Model (b = 41/10, −19/6, −7): 115/218.
* Measured couplings at M_Z give a ratio between 0.70 and 0.73: the MSSM value is inside,
  the Standard Model value is excluded.
* Unification scale ln(M_GUT/M_Z) = 2π·29.4/5.6 ≈ 33, i.e. M_GUT ≈ 2 × 10¹⁶ GeV; α_GUT⁻¹ ≈ 24.35.
* Tree level: m_h ≤ m_Z|cos 2β| ≤ 91.19 GeV — excluded by m_h = 125.25 ± 0.17 GeV.
* Leading one loop, no mixing: ln(M_S/m_t) ≈ 1.66 needed (M_S ≈ 0.9 TeV).
* Stop mixing: x(1 − x/12) ≤ 3, maximum at x = A²/M_S² = 6.
* pMSSM: 19 parameters. R-parity: (−1)^(3(B−L)+2s).
-/

namespace WikiPhysics.MinimalSupersymmetricStandardModel

open Real

/-! ## Gauge-coupling unification -/

theorem mssm_ratio : ((-3 : ℚ) - 1) / (1 - 33 / 5) = 5 / 7 := by norm_num

theorem sm_ratio : ((-7 : ℚ) - (-19 / 6)) / (-19 / 6 - 41 / 10) = 115 / 218 := by norm_num

/-- Inverse couplings at M_Z: α₃⁻¹ = 1/α_s (α_s = 0.1180 ± 0.0009), α₂⁻¹ = sin²θ_W/α,
α₁⁻¹ = (3/5)cos²θ_W/α (SU(5) normalisation). -/
axiom a1 : ℝ
axiom a2 : ℝ
axiom a3 : ℝ
axiom a1_bar : (Bar.mk 58.9 59.3).mem a1
axiom a2_bar : (Bar.mk 29.55 29.65).mem a2
axiom a3_bar : (Bar.mk 8.40 8.55).mem a3

theorem measured_ratio : 0.70 < (a3 - a2) / (a2 - a1) ∧ (a3 - a2) / (a2 - a1) < 0.73 := by
  have h1 := a1_bar; have h2 := a2_bar; have h3 := a3_bar
  unfold Bar.mem at h1 h2 h3
  have hneg : a2 - a1 < 0 := by linarith [h1.1, h2.2]
  constructor
  · rw [lt_div_iff_of_neg hneg]; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rw [div_lt_iff_of_neg hneg]; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem mssm_within_error_bar : (Bar.mk 0.70 0.73).mem (5 / 7) := by
  unfold Bar.mem; norm_num

theorem standard_model_excluded : ¬ (Bar.mk 0.70 0.73).mem (115 / 218) := by
  unfold Bar.mem; norm_num

/-- ln(M_GUT/M_Z) = 2π(α₁⁻¹ − α₂⁻¹)/(b₁ − b₂) with 59.0, 29.6. -/
theorem unification_log : 32.9 < 2 * π * (59.0 - 29.6) / (33 / 5 - 1) ∧
    2 * π * (59.0 - 29.6) / (33 / 5 - 1) < 33.1 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have e : (2 * π * (59.0 - 29.6) / (33 / 5 - 1) : ℝ) = 10.5 * π := by ring_nf; norm_num; ring
  rw [e]; constructor <;> linarith

/-- α_GUT⁻¹ = α₁⁻¹ − b₁(α₁⁻¹ − α₂⁻¹)/(b₁ − b₂): π cancels. -/
theorem alpha_gut : (59.0 : ℚ) - 33 / 5 * (59.0 - 29.6) / (33 / 5 - 1) = 24.35 := by norm_num

/-! ## Higgs mass -/

axiom m_h : ℝ
axiom m_h_bar : (pm 125.25 0.17).mem m_h

/-- Tree-level MSSM bound m_h ≤ m_Z |cos 2β|. -/
theorem tree_level_excluded (β : ℝ) : ¬ (pm 125.25 0.17).mem (91.1876 * |cos (2 * β)|) := by
  unfold Bar.mem pm
  have := abs_cos_le_one (2 * β)
  intro h; nlinarith [h.1, abs_nonneg (cos (2 * β))]

/-- Required leading-log stop contribution: (m_h² − m_Z²)π²v²/(3m_t⁴), v = 246, m_t = 172.5. -/
theorem required_log :
    1.65 < (125.25 ^ 2 - 91.1876 ^ 2) * π ^ 2 * 246 ^ 2 / (3 * 172.5 ^ 4) ∧
      (125.25 ^ 2 - 91.1876 ^ 2) * π ^ 2 * 246 ^ 2 / (3 * 172.5 ^ 4) < 1.67 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hp1 : 9.8596 < π ^ 2 := by nlinarith
  have hp2 : π ^ 2 < 9.9225 := by nlinarith
  constructor <;> nlinarith

/-- Stop-mixing term x(1 − x/12) with x = X_t²/M_S² is at most 3 (at x = 6). -/
theorem maximal_mixing (x : ℝ) : x * (1 - x / 12) ≤ 3 := by nlinarith [sq_nonneg (x - 6)]

theorem maximal_mixing_at_six : (6 : ℝ) * (1 - 6 / 12) = 3 := by norm_num

/-! ## Counting -/

theorem pmssm_parameters : [1, 1, 1, 1, 1, 1, 3, 2, 3, 2, 3].sum = 19 := by decide

/-- R-parity (−1)^(3(B−L)+2s): quark 3B = 1, 2s = 1 → +1; squark 2s = 0 → −1. -/
theorem r_parity_quark : (-1 : ℤ) ^ (1 + 1) = 1 := by norm_num
theorem r_parity_squark : (-1 : ℤ) ^ (1 + 0) = -1 := by norm_num
/-- Gluon (B = L = 0, s = 1): +1; gluino (s = ½, 2s = 1): −1. -/
theorem r_parity_gluino : (-1 : ℤ) ^ (0 + 1) = -1 := by norm_num

end WikiPhysics.MinimalSupersymmetricStandardModel
