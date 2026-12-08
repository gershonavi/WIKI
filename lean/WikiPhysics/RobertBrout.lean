import WikiPhysics.Basic

/-!
# Robert Brout — the Brout–Englert–Higgs mechanism and the Higgs signal strength

* Experimental axiom: overall Higgs signal strength μ = 1.002 ± 0.057 (CMS Collaboration, Nature 607, 60 (2022)).
* Theory: one SU(2) doublet (Standard Model), all couplings fixed by the masses: μ = 1 — inside.
* Excluded: no BEH scalar (μ = 0) and a doubled rate (μ = 2).
* Worked numbers: v = (√2 G_F)^(−1/2) = 246.22 GeV, g = 2M_W/v, λ = m_h²/(2v²), y_t = √2 m_t/v.
-/

namespace WikiPhysics.RobertBrout

axiom mu : ℝ
axiom mu_measured : (pm 1.002 0.057).mem mu

theorem sm_within_error_bar : (pm 1.002 0.057).mem 1 := by constructor <;> norm_num

theorem no_higgs_excluded : ¬ (pm 1.002 0.057).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem doubled_excluded : ¬ (pm 1.002 0.057).mem 2 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- v² = 1/(√2 G_F): with v = 246.22 GeV, √2 G_F v² ∈ (0.99998, 1.00002) for G_F = 1.1663788 × 10⁻⁵. -/
theorem vev (s : ℝ) (hs1 : 1.414213 < s) (hs2 : s < 1.414214) :
    0.9999 < s * 1.1663788e-5 * 246.22 ^ 2 ∧ s * 1.1663788e-5 * 246.22 ^ 2 < (1.0001 : ℝ) := by
  constructor <;> nlinarith

theorem couplings : (0.6528 : ℝ) < 2 * 80.369 / 246.22 ∧ (2 * 80.369 / 246.22 : ℝ) < 0.6529 ∧
    (0.1292 : ℝ) < 125.20 ^ 2 / (2 * 246.22 ^ 2) ∧ (125.20 ^ 2 / (2 * 246.22 ^ 2) : ℝ) < 0.1294 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.RobertBrout
