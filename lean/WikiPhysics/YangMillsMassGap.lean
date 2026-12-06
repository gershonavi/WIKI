import WikiPhysics.Basic

/-!
# Yang–Mills existence and mass gap — the lightest glueball

* "Experimental" axiom (lattice computation of pure SU(3) Yang–Mills): m(0⁺⁺) = 1730 ± 50 ± 80 MeV
  (Morningstar & Peardon, Phys. Rev. D 60, 034509 (1999)); errors combined in quadrature: ± 94 MeV.
* Compared value: the glueball candidate f₀(1710), PDG mass 1723 MeV — inside.
* Excluded: no mass gap (massless gluons, 0) and taking the 2⁺⁺ (2400) or 0⁻⁺ (2590) state as the lightest.
* Worked numbers: β₀ = 11 − 2n_f/3, the string tension in GeV/fm and in tonnes-force.
-/

namespace WikiPhysics.YangMillsMassGap

axiom m0pp : ℝ
axiom m0pp_lattice : (pm 1730 94).mem m0pp

theorem combined_error : (94 : ℝ) ^ 2 > 50 ^ 2 + 80 ^ 2 ∧ (95 : ℝ) ^ 2 > 50 ^ 2 + 80 ^ 2 ∧
    (93 : ℝ) ^ 2 < 50 ^ 2 + 80 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem f0_1710_within_error_bar : (pm 1730 94).mem 1723 := by constructor <;> norm_num

theorem no_gap_excluded : ¬ (pm 1730 94).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem tensor_glueball_excluded : ¬ (pm 1730 94).mem 2400 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem pseudoscalar_glueball_excluded : ¬ (pm 1730 94).mem 2590 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- β₀ = 11N/3 − 2n_f/3: 11 for pure SU(3), 23/3 for five flavours. -/
theorem beta0 : (11 * 3 / 3 - 2 * 0 / 3 : ℝ) = 11 ∧ (11 * 3 / 3 - 2 * 5 / 3 : ℝ) = 23 / 3 := by
  constructor <;> norm_num

/-- √σ = 0.44 GeV: σ = 0.1936 GeV² ≈ 0.981 GeV/fm ≈ 1.57 × 10⁵ N ≈ 16 tonnes-force. -/
theorem string_tension : (0.980 : ℝ) < 0.44 ^ 2 / 0.19733 ∧ (0.44 ^ 2 / 0.19733 : ℝ) < 0.982 ∧
    (16.0 : ℝ) < 0.981 * 1.602177e5 / 9.81 / 1000 ∧ (0.981 * 1.602177e5 / 9.81 / 1000 : ℝ) < 16.1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.YangMillsMassGap
