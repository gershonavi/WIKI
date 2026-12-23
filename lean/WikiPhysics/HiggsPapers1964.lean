import WikiPhysics.Basic

/-!
# The 1964 PRL symmetry-breaking papers — the Higgs vacuum value and the W and Z masses

* Experimental axiom: the Fermi constant from the muon lifetime,
  G_F = (1.1663788 ± 0.0000006)·10⁻⁵ GeV⁻² (MuLan / PDG).
* Within: the Higgs vacuum expectation value v = (√2 G_F)^(−1/2) lies between 246.21 and
  246.23 GeV for every G_F in the bar (stated as 246.21²·√2·G_F ≤ 1 ≤ 246.23²·√2·G_F, with √2
  supplied as the hypothesis 1.41421 < s < 1.41422). This propagates the bar; v is defined from G_F.
* Excluded: G_F = 1.1660·10⁻⁵ and 1.17·10⁻⁵ GeV⁻².
* Calculations: minimum of the Mexican-hat potential μ²φ² + λφ⁴; Higgs self-coupling
  λ = m_H²/(2v²) ≈ 0.129; degrees of freedom 4 + 4·2 = 3·3 + 2 + 1; tree-level W mass gv/2;
  125 GeV in proton masses and in kilograms.
-/

namespace WikiPhysics.HiggsPapers1964

axiom fermiG : ℝ
axiom mulan_GF : (pm 1.1663788e-5 0.0000006e-5).mem fermiG

/-- v ∈ [246.21, 246.23] GeV: 246.21²·s·G ≤ 1 ≤ 246.23²·s·G for s ≈ √2 and G in the bar. -/
theorem vev_within_error_bar (s G : ℝ) (hs : 1.41421 < s ∧ s < 1.41422)
    (hG : (pm 1.1663788e-5 0.0000006e-5).mem G) :
    246.21 ^ 2 * s * G ≤ 1 ∧ 1 ≤ 246.23 ^ 2 * s * G := by
  unfold pm Bar.mem at hG
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := hG
  constructor <;> nlinarith [mul_pos (by linarith : (0:ℝ) < s) (by linarith : (0:ℝ) < G)]

theorem gf_low_excluded : ¬ (pm 1.1663788e-5 0.0000006e-5).mem (1.1660e-5 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem gf_high_excluded : ¬ (pm 1.1663788e-5 0.0000006e-5).mem (1.17e-5 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Mexican hat V = μ²φ² + λφ⁴ (μ² < 0): φ₀² = −μ²/(2λ) makes V′ = 2μ²φ + 4λφ³ vanish. -/
theorem hat_minimum (mu2 l phi : ℝ) (hl : l ≠ 0) (h : phi ^ 2 = -mu2 / (2 * l)) :
    2 * mu2 * phi + 4 * l * phi ^ 3 = 0 := by
  have : phi ^ 3 = phi * phi ^ 2 := by ring
  rw [this, h]; field_simp; ring

/-- Higgs self-coupling λ = m_H²/(2v²) = 125.20²/(2·246.22²) between 0.1292 and 0.1294. -/
theorem self_coupling :
    (0.1292 : ℝ) < 125.20 ^ 2 / (2 * 246.22 ^ 2) ∧ (125.20 ^ 2 / (2 * 246.22 ^ 2) : ℝ) < 0.1294 := by
  constructor <;> norm_num

/-- Degrees of freedom: complex doublet (4) + four massless vectors (4·2) = three massive
vectors (3·3) + photon (2) + Higgs (1). -/
theorem dof_count : (4 : ℕ) + 4 * 2 = 3 * 3 + 2 + 1 := by norm_num

/-- Tree-level W mass g v/2 with g = 0.65174: between 80.23 and 80.24 GeV. -/
theorem w_mass : (80.23 : ℝ) < 0.65174 * 246.22 / 2 ∧ (0.65174 * 246.22 / 2 : ℝ) < 80.24 := by
  constructor <;> norm_num

/-- 125 GeV is 133.2 proton masses (0.93827 GeV each) and 2.228·10⁻²⁵ kg. -/
theorem proton_masses : (133.2 : ℝ) < 125 / 0.93827 ∧ (125 / 0.93827 : ℝ) < 133.3 := by
  constructor <;> norm_num
theorem in_kg : (125e9 : ℝ) * 1.78266192e-36 = 2.2283274e-25 := by norm_num

end WikiPhysics.HiggsPapers1964
