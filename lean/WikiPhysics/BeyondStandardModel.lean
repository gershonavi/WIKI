import WikiPhysics.Basic

/-!
# Physics beyond the Standard Model (פיזיקה מעבר למודל הסטנדרטי)

* **Koide formula.** Q = (mₑ + m_μ + m_τ)/(√mₑ + √m_μ + √m_τ)², with mₑ = 0.51099895 MeV,
  m_μ = 105.6583755 MeV and the measured m_τ = 1776.86 ± 0.12 MeV (PDG 2022). At the lower edge of the
  bar Q < 2/3, at the upper edge Q > 2/3, so Q = 2/3 is reached inside the error bar (Q is continuous
  in m_τ). Q = 1/3 (equal masses) and Q = 1 (one dominant mass) are excluded.
* **Running couplings.** One-loop 1/αᵢ(μ) = 1/αᵢ(M_Z) − bᵢ/(2π)·ln(μ/M_Z), with
  1/α₁ = 59.0, 1/α₂ = 29.6, 1/α₃ = 8.47 at M_Z. In the Standard Model (b = 41/10, −19/6, −7) the
  pairwise crossings ln(μ/M_Z) are 25.4 and 34.6 — more than 9 apart; in the MSSM (b = 33/5, 1, −3)
  they are 32.99 and 33.19 — less than 0.3 apart.
* **Hierarchy problem.** δm_H² = (3y_t²/8π²)Λ² with y_t = √2·m_t/v: for Λ = 10 TeV the correction is
  between 230 and 245 times m_H²; for Λ = 10¹⁹ GeV, more than 2·10³².
* **Proton decay.** τ ≈ M_X⁴/(α_G² m_p⁵) (ħ = 6.582·10⁻²⁵ GeV s, 1 yr = 3.156·10⁷ s, α_G = 1/40):
  M_X = 10¹⁵ GeV gives less than 5·10³¹ yr — excluded by the Super-Kamiokande bound τ > 2.4·10³⁴ yr;
  M_X = 2·10¹⁶ GeV gives more than 7·10³⁶ yr — allowed.
* Seesaw, sums of squared masses, and the vacuum-energy mismatch (arithmetic).
-/

namespace WikiPhysics.BeyondStandardModel

open Real

/-! ## Koide formula -/

noncomputable def koide (mτ : ℝ) : ℝ :=
  (0.51099895 + 105.6583755 + mτ) / (Real.sqrt 0.51099895 + Real.sqrt 105.6583755 + Real.sqrt mτ) ^ 2

axiom mTau : ℝ
axiom mTau_bar : (pm 1776.86 0.12).mem mTau

theorem koide_above_at_upper_edge : 2 / 3 < koide (1776.86 + 0.12) := by
  have ha : Real.sqrt 0.51099895 < 0.7148420 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb : Real.sqrt 105.6583755 < 10.2790261 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc : Real.sqrt (1776.86 + 0.12) < 42.1542407 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p1 := Real.sqrt_nonneg (0.51099895 : ℝ)
  have p2 := Real.sqrt_nonneg (105.6583755 : ℝ)
  have p3 := Real.sqrt_nonneg ((1776.86 : ℝ) + 0.12)
  set S := Real.sqrt 0.51099895 + Real.sqrt 105.6583755 + Real.sqrt (1776.86 + 0.12) with hS
  have hS1 : S < 53.1481088 := by rw [hS]; linarith
  have hpos : 0 < S := by
    have : (0 : ℝ) < Real.sqrt 105.6583755 := Real.sqrt_pos.mpr (by norm_num)
    rw [hS]; linarith
  have hsq : S ^ 2 < 53.1481088 ^ 2 := pow_lt_pow_left₀ hS1 hpos.le (by norm_num)
  unfold koide
  rw [← hS, lt_div_iff₀ (by positivity)]
  nlinarith

theorem koide_below_at_lower_edge : koide (1776.86 - 0.12) < 2 / 3 := by
  have ha : 0.7148419 < Real.sqrt 0.51099895 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb : 10.2790259 < Real.sqrt 105.6583755 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hc : 42.1513938 < Real.sqrt (1776.86 - 0.12) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  set S := Real.sqrt 0.51099895 + Real.sqrt 105.6583755 + Real.sqrt (1776.86 - 0.12) with hS
  have hS1 : 53.1452616 < S := by rw [hS]; linarith
  have hsq : (53.1452616 : ℝ) ^ 2 < S ^ 2 := pow_lt_pow_left₀ hS1 (by norm_num) (by norm_num)
  unfold koide
  rw [← hS, div_lt_iff₀ (by nlinarith)]
  nlinarith

theorem koide_central : (0.66665 : ℝ) < koide 1776.86 ∧ koide 1776.86 < 0.66667 := by
  have ha1 : 0.7148419 < Real.sqrt 0.51099895 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb1 : 10.2790259 < Real.sqrt 105.6583755 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hc1 : 42.1528172 < Real.sqrt 1776.86 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha2 : Real.sqrt 0.51099895 < 0.7148420 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb2 : Real.sqrt 105.6583755 < 10.2790261 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc2 : Real.sqrt 1776.86 < 42.1528173 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set S := Real.sqrt 0.51099895 + Real.sqrt 105.6583755 + Real.sqrt 1776.86 with hS
  have l : (53.146685 : ℝ) < S := by rw [hS]; linarith
  have u : S < (53.1466854 : ℝ) := by rw [hS]; linarith
  have l2 : (53.146685 : ℝ) ^ 2 < S ^ 2 := pow_lt_pow_left₀ l (by norm_num) (by norm_num)
  have u2 : S ^ 2 < (53.1466854 : ℝ) ^ 2 := pow_lt_pow_left₀ u (by linarith) (by norm_num)
  unfold koide
  rw [← hS]
  constructor
  · rw [lt_div_iff₀ (by nlinarith)]; nlinarith
  · rw [div_lt_iff₀ (by nlinarith)]; nlinarith

theorem koide_one_third_excluded : ¬ (koide 1776.86 ≤ 1 / 3) := by
  have := koide_central.1; intro h; linarith

theorem koide_one_excluded : ¬ (1 ≤ koide 1776.86) := by
  have := koide_central.2; intro h; linarith

/-- Koide's relation is equivalent to a quadratic for x = √m_τ (a = √mₑ, b = √m_μ). -/
theorem koide_quadratic (a b x : ℝ) :
    3 * (a ^ 2 + b ^ 2 + x ^ 2) - 2 * (a + b + x) ^ 2 = x ^ 2 - 4 * (a + b) * x + (a ^ 2 + b ^ 2 - 4 * a * b) := by
  ring

/-! ## Running of the gauge couplings (one loop) -/

theorem sm_crossings :
    25.4 < (59.0 - 29.6) * 2 * π / (41 / 10 + 19 / 6) ∧ (59.0 - 29.6) * 2 * π / (41 / 10 + 19 / 6) < 25.45 ∧
    34.6 < (29.6 - 8.47) * 2 * π / (-19 / 6 + 7) ∧ (29.6 - 8.47) * 2 * π / (-19 / 6 + 7) < 34.7 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem mssm_crossings :
    32.9 < (59.0 - 29.6) * 2 * π / (33 / 5 - 1) ∧ (59.0 - 29.6) * 2 * π / (33 / 5 - 1) < 33.05 ∧
    33.1 < (29.6 - 8.47) * 2 * π / (1 + 3) ∧ (29.6 - 8.47) * 2 * π / (1 + 3) < 33.25 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-! ## Hierarchy problem -/

/-- 3y_t²/(8π²) · Λ²/m_H² with y_t² = 2 m_t²/v², m_t = 172.57, v = 246.22, m_H = 125.2, Λ = 10⁴ GeV. -/
theorem hierarchy_10TeV :
    230 < 3 * (2 * 172.57 ^ 2 / 246.22 ^ 2) / (8 * π ^ 2) * (1e4 ^ 2 / 125.2 ^ 2) ∧
    3 * (2 * 172.57 ^ 2 / 246.22 ^ 2) / (8 * π ^ 2) * (1e4 ^ 2 / 125.2 ^ 2) < 245 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have s1 : (3.141592 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have s2 : π ^ 2 < (3.141593 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  have hp : (0 : ℝ) < 8 * π ^ 2 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; nlinarith

theorem hierarchy_planck :
    2e32 < 3 * (2 * 172.57 ^ 2 / 246.22 ^ 2) / (8 * π ^ 2) * (1e19 ^ 2 / 125.2 ^ 2) := by
  have h2 := Real.pi_lt_d6
  have h1 := Real.pi_gt_d6
  have s2 : π ^ 2 < (3.141593 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  have hp : (0 : ℝ) < 8 * π ^ 2 := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; nlinarith

/-! ## Proton decay -/

axiom protonLifetime : ℝ
/-- Super-Kamiokande, p → e⁺π⁰ (90% CL), years. -/
axiom protonLifetime_bound : 2.4e34 ≤ protonLifetime

noncomputable def tauProton (MX : ℝ) : ℝ := MX ^ 4 / ((1 / 40) ^ 2 * 0.938 ^ 5) * 6.582e-25 / 3.156e7

theorem minimal_su5_excluded : tauProton 1e15 < 2.4e34 := by unfold tauProton; norm_num

theorem heavy_gut_allowed : 2.4e34 < tauProton 2e16 := by unfold tauProton; norm_num

/-! ## Arithmetic of the worked examples -/

/-- Seesaw: m_D = 173 GeV, m_ν = 0.05 eV ⇒ M = m_D²/m_ν between 5.9·10¹⁴ and 6.0·10¹⁴ GeV. -/
theorem seesaw_scale : (5.9e14 : ℝ) < (173e9) ^ 2 / 0.05 / 1e9 ∧ (173e9 : ℝ) ^ 2 / 0.05 / 1e9 < 6.0e14 := by
  norm_num

/-- Σ m_f² / (v²/2) for t, b, c, τ, μ, and Σ m_B² / (v²/2) for W, Z, H. -/
theorem mass_sums :
    (0.98 : ℝ) < (172.57 ^ 2 + 4.183 ^ 2 + 1.273 ^ 2 + 1.777 ^ 2 + 0.1057 ^ 2) / (246.22 ^ 2 / 2) ∧
    (172.57 ^ 2 + 4.183 ^ 2 + 1.273 ^ 2 + 1.777 ^ 2 + 0.1057 ^ 2) / (246.22 ^ 2 / 2) < (0.99 : ℝ) ∧
    (1.004 : ℝ) < (80.37 ^ 2 + 91.188 ^ 2 + 125.2 ^ 2) / (246.22 ^ 2 / 2) ∧
    (80.37 ^ 2 + 91.188 ^ 2 + 125.2 ^ 2) / (246.22 ^ 2 / 2) < (1.005 : ℝ) := by
  norm_num

/-- Planck-scale vacuum energy (1.22·10¹⁹ GeV)⁴ against the observed (2.3 meV)⁴: more than 10¹²². -/
theorem vacuum_mismatch : (1e122 : ℝ) < (1.22e19) ^ 4 / (2.3e-12) ^ 4 := by norm_num

end WikiPhysics.BeyondStandardModel
