import WikiPhysics.Basic

/-!
# Grand Unified Theory (תורת האיחוד הגדול)

Inputs (quoted from memory, used as exact): `1/α₁(m_Z) = 59.0` (GUT-normalised hypercharge),
`1/α₂(m_Z) = 29.6`, `1/α₃(m_Z) = 8.47`; one-loop coefficients `b = (41/10, −19/6, −7)` (SM) and
`(33/5, 1, −3)` (MSSM, superpartners from m_Z).

Exact group theory (SU(5)):
* `charge_quantization`: tracelessness of the charge in the 5̄, `3q + (−1) + 0 = 0`, forces
  `q = 1/3` (the charge of d^c);
* `ten_traceless`: the charges in the 10 (u, d in three colours, u^c in three colours, e^c)
  add up to zero;
* `weinberg_angle`: `sin²θ_W = tr T₃²/tr Q²` over the 5̄ equals `3/8`;
* `hypercharge_normalisation`: `tr Y²/tr T₃² = 5/3` over the 5̄, so `g₁ = √(5/3) g_Y`.

Running (one loop, `t = ln(μ/m_Z)`, `1/αᵢ(t) = 1/αᵢ(m_Z) − bᵢ t/(2π)`):
* `sm_crossings`: α₁ and α₂ meet at `t ∈ (25.4, 25.5)` (≈10¹³ GeV), α₂ and α₃ at
  `t ∈ (34.6, 34.7)` (≈10¹⁷ GeV) — no common point;
* `mssm_crossings`: `t ∈ (32.9, 33.1)` and `(33.1, 33.3)` (≈2×10¹⁶ GeV), and the unified
  coupling `1/α_G ∈ (24.2, 24.4)`.

Estimates:
* `seesaw`: `v²/M = 174²/10¹⁵` GeV = 0.0303 eV;
* `proton_estimates`: `τ ≈ M_X⁴/(α_G² m_p⁵)` (no prefactor; ħ = 6.582e-25 GeV s,
  1 yr = 3.156e7 s) is in `(1.7, 1.9)×10³¹` yr for `M_X = 10¹⁵ GeV` and in `(2.8, 3.0)×10³⁶` yr
  for `M_X = 2×10¹⁶ GeV`, with `α_G = 1/25`, `m_p = 0.938 GeV`.

Experiment (one axiom):
* `tau_limit`: Super-Kamiokande lower bound on the partial lifetime for `p → e⁺π⁰`,
  `2.4×10³⁴` years (published one-sided limit, quoted from memory).
  `minimal_nonsusy_excluded`: the 10¹⁵ GeV estimate is below the bound by three orders of
  magnitude; `susy_scale_allowed`: the 2×10¹⁶ GeV estimate is above it. Both are order-of-
  magnitude estimates; the hadronic prefactor (up to a factor of order 10–100) is not included.
-/

namespace WikiPhysics.GrandUnification

noncomputable section

theorem charge_quantization (q : ℚ) (h : 3 * q + (-1) + 0 = 0) : q = 1 / 3 := by linarith

theorem ten_traceless : (3 : ℚ) * (2 / 3) + 3 * (-1 / 3) + 3 * (-2 / 3) + 1 = 0 := by norm_num

theorem weinberg_angle :
    ((0 : ℚ) + 0 + 0 + (1 / 2) ^ 2 + (-1 / 2) ^ 2) / (3 * (1 / 3) ^ 2 + (-1) ^ 2 + 0 ^ 2) = 3 / 8 := by
  norm_num

theorem hypercharge_normalisation :
    ((3 : ℚ) * (1 / 3) ^ 2 + 2 * (-1 / 2) ^ 2) / ((0 : ℚ) + 0 + 0 + (1 / 2) ^ 2 + (-1 / 2) ^ 2) = 5 / 3 := by
  norm_num

/-- `t` at which `1/α_i = 1/α_j`: `t = 2π (1/α_i − 1/α_j)/(b_i − b_j)`. -/
def tcross (d db : ℝ) : ℝ := 2 * Real.pi * d / db

theorem pi_facts : (3.1415 : ℝ) < Real.pi ∧ Real.pi < 3.1416 := ⟨Real.pi_gt_d4, Real.pi_lt_d4⟩

theorem sm_crossings : (25.4 : ℝ) < tcross 29.4 (41 / 10 + 19 / 6) ∧ tcross 29.4 (41 / 10 + 19 / 6) < 25.5 ∧
    (34.6 : ℝ) < tcross 21.13 (-19 / 6 + 7) ∧ tcross 21.13 (-19 / 6 + 7) < 34.7 := by
  obtain ⟨p1, p2⟩ := pi_facts
  unfold tcross
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> nlinarith

theorem mssm_crossings : (32.9 : ℝ) < tcross 29.4 (33 / 5 - 1) ∧ tcross 29.4 (33 / 5 - 1) < 33.1 ∧
    (33.1 : ℝ) < tcross 21.13 (1 + 3) ∧ tcross 21.13 (1 + 3) < 33.3 ∧
    (24.2 : ℝ) < 29.6 - 1 / (2 * Real.pi) * tcross 21.13 (1 + 3) ∧
    29.6 - 1 / (2 * Real.pi) * tcross 21.13 (1 + 3) < 24.4 := by
  obtain ⟨p1, p2⟩ := pi_facts
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have e : 1 / (2 * Real.pi) * tcross 21.13 (1 + 3) = 21.13 / 4 := by
    unfold tcross
    first | (field_simp; ring) | field_simp
  rw [e]
  unfold tcross
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> nlinarith

theorem seesaw : (174 : ℝ) ^ 2 / 1e15 * 1e9 = 0.030276 := by norm_num

def tau_years (M : ℝ) : ℝ := M ^ 4 / ((1 / 25) ^ 2 * 0.938 ^ 5) * 6.582e-25 / 3.156e7

theorem proton_estimates : (1.7e31 : ℝ) < tau_years 1e15 ∧ tau_years 1e15 < 1.9e31 ∧
    (2.8e36 : ℝ) < tau_years 2e16 ∧ tau_years 2e16 < 3.0e36 := by
  unfold tau_years; norm_num

/-- Super-Kamiokande lower bound on τ(p → e⁺π⁰), years. -/
axiom tau_limit : ℝ
axiom tau_limit_value : tau_limit = 2.4e34

theorem minimal_nonsusy_excluded : 1000 * tau_years 1e15 < tau_limit := by
  have := proton_estimates; rw [tau_limit_value]; linarith [this.2.1]

theorem susy_scale_allowed : tau_limit < tau_years 2e16 := by
  have := proton_estimates; rw [tau_limit_value]; linarith [this.2.2.1]

end

end WikiPhysics.GrandUnification
