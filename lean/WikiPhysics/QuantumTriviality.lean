import Mathlib

/-!
# Quantum triviality (טריוויאליות קוונטית)

What is checked:
* `one_loop_flow`: `λ(t) = λ₀/(1 − bλ₀t)` solves `dλ/dt = bλ²` wherever `1 − bλ₀t ≠ 0`.
* `landau_pole`: the denominator vanishes at `t = 1/(bλ₀)`.
* `triviality_bound`: if `1/λ = 1/λ_Λ + bL` with `λ_Λ, b, L > 0`, then `λ ≤ 1/(bL)`.
* `phi4_exponent`: `16π²/3` lies between 52.6 and 52.7.
* `qed_exponent_within_error_bar`: from the CODATA bar on `1/α`, `3π/(2α)` lies between
  645.7 and 645.9 (so the one-loop QED Landau pole is near `e^{645.8} m_e`).
* `higgs_lambda_within_error_bar`: from the PDG bar on `m_H`, `λ = m_H²/(2v²)` lies between
  0.1290 and 0.1298.
* `higgs_beyond_planck`: then `v·exp(2π²/(3λ)) > 1.22e19 GeV`, i.e. the one-loop Landau
  pole of the Higgs self-coupling lies beyond the Planck scale.
* `heavy_higgs_700`: for `m_H = 700 GeV`, `λ` is between 4.04 and 4.05 and the exponent
  `2π²/(3λ)` is between 1.62 and 1.64.

**Experimental axioms (published bars).** `inverse_alpha`: CODATA 2018,
`1/α = 137.035999084(21)`, used as the interval 137.035999 – 137.036000.
`higgs_mass`: PDG 2022, `m_H = 125.25 ± 0.17 GeV`, used as 125.08 – 125.42 GeV.
`v = 246.22 GeV` (from the Fermi constant) is an input.

Not checked: the one-loop beta-function coefficients themselves, the non-perturbative
triviality results (Aizenman, Fröhlich, Aizenman–Duminil-Copin), the top-quark contribution and
the figure.
-/

namespace WikiPhysics.QuantumTriviality

noncomputable section

theorem one_loop_flow (b l0 t : ℝ) (h : 1 - b * l0 * t ≠ 0) :
    HasDerivAt (fun s : ℝ => l0 / (1 - b * l0 * s))
      (b * (l0 / (1 - b * l0 * t)) ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ => 1 - b * l0 * s) (-(b * l0)) t := by
    have := ((hasDerivAt_id t).const_mul (b * l0)).const_sub 1
    simpa using this
  have h2 := (hasDerivAt_const t l0).div hd h
  convert h2 using 1
  first | (field_simp; ring) | field_simp

theorem landau_pole (b l0 : ℝ) (hb : b ≠ 0) (hl : l0 ≠ 0) : 1 - b * l0 * (1 / (b * l0)) = 0 := by
  first | (field_simp; ring) | field_simp

theorem triviality_bound (l lΛ b L : ℝ) (hl : 0 < l) (hΛ : 0 < lΛ) (hb : 0 < b) (hL : 0 < L)
    (h : 1 / l = 1 / lΛ + b * L) : l ≤ 1 / (b * L) := by
  have hbL : 0 < b * L := by positivity
  have h1 : b * L ≤ 1 / l := by
    have : 0 < 1 / lΛ := by positivity
    linarith
  rw [le_div_iff₀ hbL]
  have h2 := (le_div_iff₀ hl).mp h1
  calc l * (b * L) = b * L * l := by ring
    _ ≤ 1 := h2

theorem phi4_exponent : (52.6 : ℝ) < 16 * Real.pi ^ 2 / 3 ∧ 16 * Real.pi ^ 2 / 3 < (52.7 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Inverse fine-structure constant (CODATA 2018), published bar. -/
axiom invAlpha : ℝ
axiom inverse_alpha : (137.035999 : ℝ) < invAlpha ∧ invAlpha < (137.036000 : ℝ)

theorem qed_exponent_within_error_bar :
    (645.7 : ℝ) < 3 * Real.pi * invAlpha / 2 ∧ 3 * Real.pi * invAlpha / 2 < (645.9 : ℝ) := by
  obtain ⟨a1, a2⟩ := inverse_alpha
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Higgs boson mass in GeV (PDG 2022), published bar. -/
axiom mH : ℝ
axiom higgs_mass : (125.08 : ℝ) < mH ∧ mH < (125.42 : ℝ)

def vev : ℝ := 246.22

theorem higgs_lambda_within_error_bar :
    (0.1290 : ℝ) < mH ^ 2 / (2 * vev ^ 2) ∧ mH ^ 2 / (2 * vev ^ 2) < (0.1298 : ℝ) := by
  obtain ⟨m1, m2⟩ := higgs_mass
  unfold vev
  have s1 : (125.08 : ℝ) ^ 2 < mH ^ 2 := by nlinarith
  have s2 : mH ^ 2 < (125.42 : ℝ) ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem higgs_beyond_planck :
    (1.22e19 : ℝ) < vev * Real.exp (2 * Real.pi ^ 2 / (3 * (mH ^ 2 / (2 * vev ^ 2)))) := by
  obtain ⟨l1, l2⟩ := higgs_lambda_within_error_bar
  have p1 := Real.pi_gt_d4
  set lam := mH ^ 2 / (2 * vev ^ 2) with hlam
  have hpos : 0 < lam := by linarith
  have hexp : (50 : ℝ) < 2 * Real.pi ^ 2 / (3 * lam) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have h50 : Real.exp 50 = Real.exp 1 ^ 50 := by
    rw [← Real.exp_nat_mul]; norm_num
  have e1 := Real.exp_one_gt_d9
  have hpow : (2.7 : ℝ) ^ 50 < Real.exp 1 ^ 50 := by
    apply pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have hmono : Real.exp 50 < Real.exp (2 * Real.pi ^ 2 / (3 * lam)) := Real.exp_lt_exp.mpr hexp
  have hbig : (1.22e19 : ℝ) < vev * (2.7 : ℝ) ^ 50 := by unfold vev; norm_num
  have hv : 0 < vev := by unfold vev; norm_num
  calc (1.22e19 : ℝ) < vev * (2.7 : ℝ) ^ 50 := hbig
    _ < vev * Real.exp 1 ^ 50 := by exact mul_lt_mul_of_pos_left hpow hv
    _ = vev * Real.exp 50 := by rw [h50]
    _ < vev * Real.exp (2 * Real.pi ^ 2 / (3 * lam)) := mul_lt_mul_of_pos_left hmono hv

theorem heavy_higgs_700 :
    (4.04 : ℝ) < 700 ^ 2 / (2 * vev ^ 2) ∧ 700 ^ 2 / (2 * vev ^ 2) < (4.05 : ℝ) ∧
      (1.62 : ℝ) < 2 * Real.pi ^ 2 / (3 * 4.0413) ∧ 2 * Real.pi ^ 2 / (3 * 4.0413) < (1.64 : ℝ) := by
  unfold vev
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end

end WikiPhysics.QuantumTriviality
