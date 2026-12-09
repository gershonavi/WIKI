import WikiPhysics.Basic

/-!
# SLAC — the tau lifetime from lepton universality

* Experimental axiom: τ-lepton lifetime 290.3 ± 0.5 fs (Particle Data Group 2024).
* Theory: lepton universality, τ_τ = τ_μ (m_μ/m_τ)⁵ B_e, with τ_μ = 2.1969811 μs, m_μ = 105.6583755 MeV,
  m_τ = 1776.86 MeV and B_e = 0.1782 ± 0.0004. Over the B_e range the prediction is 290.4–291.7 fs; at the
  lower end of that range it lies inside the measured bar (the theory bar comes from B_e, stated in the article).
* Excluded: a tau that decays only to e ν ν̄ (B_e = 1, about 1633 fs) and a heavier 1800 MeV tau (about 273 fs).
* Worked numbers: (m_μ/m_τ)⁵, the LCLS wavelength at 13.6 GeV, the Lorentz contraction of the 3.2 km linac.
-/

namespace WikiPhysics.SLAC

axiom tauLife : ℝ
axiom tauLife_measured : (pm 290.3e-15 0.5e-15).mem tauLife

noncomputable def pred (mt B : ℝ) : ℝ := 2.1969811e-6 * (105.6583755 / mt) ^ 5 * B

theorem universality_within_error_bar : (pm 290.3e-15 0.5e-15).mem (pred 1776.86 0.1778) := by
  unfold pred; constructor <;> norm_num

theorem central_prediction : 291.0e-15 < pred 1776.86 0.1782 ∧ pred 1776.86 0.1782 < (291.1e-15 : ℝ) := by
  unfold pred; constructor <;> norm_num

theorem electron_only_excluded : ¬ (pm 290.3e-15 0.5e-15).mem (pred 1776.86 1) := by
  unfold pred; rintro ⟨_, h2⟩; norm_num at h2

theorem heavy_tau_excluded : ¬ (pm 290.3e-15 0.5e-15).mem (pred 1800 0.1782) := by
  unfold pred; rintro ⟨h1, _⟩; norm_num at h1

/-- LCLS: 0.03 · (1 + 3.5²/2) / (2 γ²) with γ = 13600/0.51099895, between 0.150 and 0.151 nm. -/
theorem lcls : (0.150e-9 : ℝ) < 0.03 * (1 + 3.5 ^ 2 / 2) / (2 * (13600 / 0.51099895) ^ 2) ∧
    0.03 * (1 + 3.5 ^ 2 / 2) / (2 * (13600 / 0.51099895 : ℝ) ^ 2) < 0.151e-9 := by
  constructor <;> norm_num

/-- 3200 m contracted by γ = 50000/0.51099895: about 3.3 cm. -/
theorem contraction : (0.032 : ℝ) < 3200 / (50000 / 0.51099895) ∧ (3200 / (50000 / 0.51099895) : ℝ) < 0.033 := by
  constructor <;> norm_num

end WikiPhysics.SLAC
