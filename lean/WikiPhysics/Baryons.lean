import WikiPhysics.Basic

/-!
# רשימת בריונים (List of baryons)

Masses (MeV/c²) are PDG values with their error bars, stated as axioms.
Theory: SU(3) flavour symmetry broken by the strange-quark mass, in the form of the
Gell-Mann–Okubo mass relations.
-/

namespace WikiPhysics.Baryons

/-! ## Measured masses (axioms with error bars) -/

axiom m_p : ℝ
axiom m_p_bar : 938.27208 ≤ m_p ∧ m_p ≤ 938.27210
axiom m_n : ℝ
axiom m_n_bar : 939.56541 ≤ m_n ∧ m_n ≤ 939.56543
axiom m_Lambda : ℝ
axiom m_Lambda_bar : 1115.677 ≤ m_Lambda ∧ m_Lambda ≤ 1115.689
axiom m_SigmaP : ℝ
axiom m_SigmaP_bar : 1189.30 ≤ m_SigmaP ∧ m_SigmaP ≤ 1189.44
axiom m_Sigma0 : ℝ
axiom m_Sigma0_bar : 1192.618 ≤ m_Sigma0 ∧ m_Sigma0 ≤ 1192.666
axiom m_SigmaM : ℝ
axiom m_SigmaM_bar : 1197.419 ≤ m_SigmaM ∧ m_SigmaM ≤ 1197.479
axiom m_Xi0 : ℝ
axiom m_Xi0_bar : 1314.66 ≤ m_Xi0 ∧ m_Xi0 ≤ 1315.06
axiom m_XiM : ℝ
axiom m_XiM_bar : 1321.64 ≤ m_XiM ∧ m_XiM ≤ 1321.78
axiom m_Omega : ℝ
axiom m_Omega_bar : 1672.16 ≤ m_Omega ∧ m_Omega ≤ 1672.74

/-! ## Octet: 2(m_N + m_Ξ) = 3 m_Λ + m_Σ to better than 1 % -/

noncomputable def mN : ℝ := (m_p + m_n) / 2
noncomputable def mXi : ℝ := (m_Xi0 + m_XiM) / 2
noncomputable def mSigma : ℝ := (m_SigmaP + m_Sigma0 + m_SigmaM) / 3

/-- The two sides of the Gell-Mann–Okubo relation differ by less than 1 % of the right side
(the actual difference is about 0.57 %). -/
theorem gmo_octet_within_one_percent :
    |2 * (mN + mXi) - (3 * m_Lambda + mSigma)| < 0.01 * (3 * m_Lambda + mSigma) := by
  obtain ⟨p1, p2⟩ := m_p_bar; obtain ⟨n1, n2⟩ := m_n_bar
  obtain ⟨l1, l2⟩ := m_Lambda_bar
  obtain ⟨a1, a2⟩ := m_SigmaP_bar; obtain ⟨b1, b2⟩ := m_Sigma0_bar; obtain ⟨c1, c2⟩ := m_SigmaM_bar
  obtain ⟨x1, x2⟩ := m_Xi0_bar; obtain ⟨y1, y2⟩ := m_XiM_bar
  unfold mN mXi mSigma
  rw [abs_lt]
  constructor <;> linarith

/-! ## Decuplet: equal spacing predicts the Ω⁻

Δ(1232), Σ*(1385) (mean of 1382.80, 1383.7, 1387.2), Ξ*(1530) (mean of 1531.80, 1535.0).
The Ω⁻ is predicted one more step above Ξ*, with the step taken as the mean of the two
measured steps. -/

def mDelta : ℝ := 1232
noncomputable def mSigmaStar : ℝ := (1382.80 + 1383.7 + 1387.2) / 3
noncomputable def mXiStar : ℝ := (1531.80 + 1535.0) / 2

/-- Equal-spacing prediction: m_Ω = m_Ξ* + ((m_Σ* − m_Δ) + (m_Ξ* − m_Σ*)) / 2. -/
noncomputable def omegaPrediction : ℝ := mXiStar + ((mSigmaStar - mDelta) + (mXiStar - mSigmaStar)) / 2

theorem omega_prediction_value : 1684 < omegaPrediction ∧ omegaPrediction < 1684.2 := by
  unfold omegaPrediction mXiStar mSigmaStar mDelta; constructor <;> norm_num

/-- The prediction agrees with the measured Ω⁻ mass to better than 1 %. -/
theorem omega_within_one_percent : |omegaPrediction - m_Omega| < 0.01 * m_Omega := by
  obtain ⟨o1, o2⟩ := m_Omega_bar
  have h := omega_prediction_value
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

/-! ## Width and lifetime: τ = ħ / Γ

ħ = h / (2π) = 6.582119569… × 10⁻²² MeV s. The Δ(1232) has Γ = 117 ± 3 MeV (axiom); the table's
lifetime (5.63 ± 0.14) × 10⁻²⁴ s is then derived. -/

def hbar_MeVs : ℝ := 6.582119569e-22

axiom Gamma_Delta : ℝ
axiom Gamma_Delta_bar : 114 ≤ Gamma_Delta ∧ Gamma_Delta ≤ 120

/-- τ = ħ/Γ lies between 5.48 and 5.78 (× 10⁻²⁴ s) for every Γ in the bar; the table quotes
5.63 ± 0.14, the same interval to first order in the error. -/
theorem delta_lifetime_from_width :
    5.48e-24 ≤ hbar_MeVs / Gamma_Delta ∧ hbar_MeVs / Gamma_Delta ≤ 5.78e-24 := by
  obtain ⟨g1, g2⟩ := Gamma_Delta_bar
  have hg : 0 < Gamma_Delta := by linarith
  unfold hbar_MeVs
  constructor
  · rw [le_div_iff₀ hg]; nlinarith
  · rw [div_le_iff₀ hg]; nlinarith

/-! ## Quark-model counting

Three light flavours: 3 × 3 × 3 = 27 = 10 + 8 + 8 + 1. -/
theorem su3_count : 3 * 3 * 3 = 10 + 8 + 8 + 1 := by norm_num

/-- Charges: Δ⁺⁺ = uuu has 3 × 2/3 = 2, Ω⁻ = sss has 3 × (−1/3) = −1. -/
theorem delta_pp_charge : (3 : ℚ) * (2 / 3) = 2 := by norm_num
theorem omega_charge : (3 : ℚ) * (-1 / 3) = -1 := by norm_num

end WikiPhysics.Baryons
