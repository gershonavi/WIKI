import WikiPhysics.Basic

/-!
# Anomalous magnetic dipole moment — Schwinger term, electron and muon comparisons

* Experimental axioms:
  - fine-structure constant, CODATA 2022: α⁻¹ = 137.035999177 ± 0.000000021;
  - electron anomaly (Fan et al., 2023): a_e = 0.00115965218059 ± 0.00000000000013;
  - muon anomaly, world average after the final Fermilab result (2025):
    a_μ = 0.001165920715 ± 0.000000000145.
* Exclusion: the one-loop Schwinger term α/(2π) alone lies outside the a_e bar (the measurement
  sees the higher loops).
* Muon: the Standard-Model value of the 2025 Theory Initiative White Paper,
  0.00116592033 ± 0.00000000062, overlaps the measured bar (`within_error_bar` as interval
  overlap); the 2020 White Paper value 0.00116591810 ± 0.00000000043 does not overlap it (the
  former 4–5σ "anomaly"). These are 1σ intervals; overlap of 1σ intervals is a coarse criterion.
* Tau: the CMS bound −0.0022 … 0.0041 contains both the SM value 0.00117721 and the Dirac value 0:
  no discrimination.
-/

namespace WikiPhysics.AnomalousMagneticMoment

def alphaInv : Bar := ⟨137.035999177 - 0.000000021, 137.035999177 + 0.000000021⟩
def aE : Bar := ⟨0.00115965218059 - 0.00000000000013, 0.00115965218059 + 0.00000000000013⟩
def aMu : Bar := ⟨0.001165920715 - 0.000000000145, 0.001165920715 + 0.000000000145⟩

axiom alphaInvMeasured : ℝ
axiom alphaInv_measured : alphaInv.mem alphaInvMeasured
axiom aEMeasured : ℝ
axiom aE_measured : aE.mem aEMeasured
axiom aMuMeasured : ℝ
axiom aMu_measured : aMu.mem aMuMeasured

/-- For α⁻¹ in its bar, the Schwinger term 1/(2π α⁻¹) exceeds the upper end of the a_e bar. -/
theorem schwinger_excluded (ai : ℝ) (h : alphaInv.mem ai) : ¬ aE.mem (1 / (2 * Real.pi * ai)) := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (137.035999177 - 0.000000021 : ℝ) ≤ ai := h1
  have h2' : ai ≤ (137.035999177 + 0.000000021 : ℝ) := h2
  have p2 := Real.pi_lt_d4
  have p1 := Real.pi_gt_d2
  rintro ⟨_, hu⟩
  have hu' : 1 / (2 * Real.pi * ai) ≤ (0.00115965218059 + 0.00000000000013 : ℝ) := hu
  have hpos : 0 < 2 * Real.pi * ai := by positivity
  rw [div_le_iff₀ hpos] at hu'
  have hprod : Real.pi * ai ≤ 3.1416 * (137.035999177 + 0.000000021) := by
    have hai : (0 : ℝ) ≤ ai := by linarith
    nlinarith
  nlinarith

/-- 2025 Standard-Model interval overlaps the measured interval. -/
theorem within_error_bar :
    (0.00116592033 - 0.00000000062 : ℝ) ≤ 0.001165920715 + 0.000000000145 ∧
    (0.001165920715 - 0.000000000145 : ℝ) ≤ 0.00116592033 + 0.00000000062 := by
  constructor <;> norm_num

/-- 2020 Standard-Model interval lies entirely below the measured interval. -/
theorem wp2020_excluded : (0.00116591810 + 0.00000000043 : ℝ) < 0.001165920715 - 0.000000000145 := by
  norm_num

/-- Tau: both the SM value and the Dirac value lie in the CMS interval. -/
theorem tau_no_discrimination :
    (-0.0022 : ℝ) ≤ 0.00117721 ∧ (0.00117721 : ℝ) ≤ 0.0041 ∧ (-0.0022 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0.0041 := by
  norm_num

/-- Definition a = (g − 2)/2: proton g_p = 5.5857 gives a_p ≈ 1.79. -/
theorem proton_anomaly : ((5.5857 : ℝ) - 2) / 2 = 1.79285 := by norm_num

end WikiPhysics.AnomalousMagneticMoment
