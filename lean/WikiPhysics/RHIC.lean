import WikiPhysics.Basic

/-!
# RHIC — freeze-out at the QCD transition

* Experimental axiom: the limiting chemical freeze-out temperature from hadron-resonance-gas fits to STAR
  Beam Energy Scan data, T_lim = 158.5 ± 3 MeV (arXiv:1311.7508).
* Theory: lattice QCD pseudo-critical temperature T_c = 156.5 MeV (HotQCD 2019, ± 1.5) — inside.
* Excluded: the old bag-model value T_c ≈ 200 MeV and the kinetic freeze-out temperature ≈ 100–120 MeV.
* Worked numbers: g_eff = 47.5 for a three-flavour quark–gluon gas versus 3 for pions,
  the Au rigidity Bρ = p/(Ze), the Bjorken energy density.
-/

namespace WikiPhysics.RHIC

axiom Tlim : ℝ
axiom Tlim_measured : (pm 158.5 3).mem Tlim

theorem lattice_within_error_bar : (pm 158.5 3).mem 156.5 := by constructor <;> norm_num

theorem bag_model_excluded : ¬ (pm 158.5 3).mem 200 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem kinetic_excluded : ¬ (pm 158.5 3).mem 120 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Degrees of freedom: gluons 8·2, quarks (7/8)·3 colours·2 spins·2 (q, q̄)·3 flavours. -/
theorem g_qgp : (8 * 2 : ℝ) + 7 / 8 * (3 * 2 * 2 * 3) = 47.5 := by norm_num

theorem ratio_to_pions : (15 : ℝ) < 47.5 / 3 ∧ (47.5 / 3 : ℝ) < 16 := by constructor <;> norm_num

/-- Gold rigidity at 100 GeV/nucleon: 197 · 100 / (0.299792458 · 79) between 831 and 833 T·m
(using p ≈ 197 × 100 GeV/c; the mass correction is below 10⁻⁴). -/
theorem gold_rigidity : (831 : ℝ) < 197 * 100 / (0.299792458 * 79) ∧ (197 * 100 / (0.299792458 * 79) : ℝ) < 833 := by
  constructor <;> norm_num

theorem bending_radius : (240 : ℝ) < 832 / 3.45 ∧ (832 / 3.45 : ℝ) < 242 := by constructor <;> norm_num

/-- Bjorken: 620 GeV / (1 fm · π (1.18 · 5.8186)² fm²) between 4.1 and 4.3 GeV/fm³ (197^{1/3} ≈ 5.8186). -/
theorem bjorken : (4.1 : ℝ) < 620 / (Real.pi * (1.18 * 5.8186) ^ 2) ∧ 620 / (Real.pi * (1.18 * 5.8186) ^ 2) < (4.3 : ℝ) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have hd : 0 < Real.pi * (1.18 * 5.8186) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

end WikiPhysics.RHIC
