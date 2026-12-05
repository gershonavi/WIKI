import WikiPhysics.Basic

/-!
# Parton (particle physics) (פרטון (פיזיקת חלקיקים))

* HERA: √s = √(4·27.5·920) GeV ∈ (318.1, 318.2) GeV.
* Resolution at Q = 100 GeV: ħc/Q = 0.1973/100 fm ≈ 0.002 fm, 1/400 of the proton radius (0.84 fm).
* Higgs production at √s = 13.6 TeV: typical gluon momentum fraction x ≈ m_H/√s = 125/13600 ∈ (0.0091, 0.0093).
* Quark counting: proton uud has charge 2·(2/3) − 1/3 = 1; neutron udd has 0.
* Naive valence model (u = 2d in the proton, isospin for the neutron): ∫F₂ᵖ dx/x = (4/9)·2 + (1/9)·1 = 1,
  ∫F₂ⁿ dx/x = 2/3.
* Gottfried sum S_G = 1/3 − (2/3)∫(d̄ − ū)dx. NMC (1994): S_G = 0.235 ± 0.026 — the flavour-symmetric sea
  (1/3) is excluded; with E866's ∫(d̄ − ū) = 0.118 the prediction 0.2547 is inside; conversely NMC implies
  ∫(d̄ − ū) ∈ (0.10, 0.19).
* One-loop QCD coefficient with five flavours: b₀ = (33 − 2·5)/(12π) ∈ (0.610, 0.611).
-/

namespace WikiPhysics.Parton

theorem hera_energy : 318.1 < Real.sqrt (4 * 27.5 * 920) ∧ Real.sqrt (4 * 27.5 * 920) < 318.2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem resolution : (0.1973 : ℝ) / 100 < 0.84 / 400 := by norm_num

theorem higgs_x : (0.0091 : ℝ) < 125 / 13600 ∧ (125 : ℝ) / 13600 < 0.0093 := by norm_num

theorem proton_charge : (2 : ℚ) * (2 / 3) + (-1 / 3) = 1 := by norm_num
theorem neutron_charge : (2 / 3 : ℚ) + 2 * (-1 / 3) = 0 := by norm_num

theorem naive_F2 : (4 / 9 : ℚ) * 2 + 1 / 9 * 1 = 1 ∧ (4 / 9 : ℚ) * 1 + 1 / 9 * 2 = 2 / 3 := by norm_num

axiom S_G : ℝ
axiom S_G_bar : (pm 0.235 0.026).mem S_G

theorem symmetric_sea_excluded : ¬ (pm 0.235 0.026).mem (1 / 3) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem e866_within_error_bar : (pm 0.235 0.026).mem (1 / 3 - 2 / 3 * 0.118) := by
  constructor <;> norm_num

theorem nmc_implies_asymmetry (s : ℝ) (hs : (pm 0.235 0.026).mem s) :
    0.10 < (1 / 3 - s) * (3 / 2) ∧ (1 / 3 - s) * (3 / 2) < 0.19 := by
  obtain ⟨h1, h2⟩ := hs
  norm_num at h1 h2
  constructor <;> linarith

theorem b0_five_flavours : 0.610 < (33 - 2 * 5) / (12 * Real.pi) ∧ (33 - 2 * 5) / (12 * Real.pi) < 0.611 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : 0 < 12 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.Parton
