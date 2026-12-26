import WikiPhysics.Basic

/-!
# Cabibbo angle (זווית קביבו)

What is checked here:
* `two_generation_cos`: if the 2 × 2 Cabibbo matrix were exactly unitary, sin θ_C = 0.2243
  would give cos θ_C ∈ (0.9745, 0.9746).
* `vud_from_superallowed`: `|V_ud|² = 2984.43 s / (𝓕t (1 + Δ_R^V))` with 𝓕t = 3072.24 s and
  Δ_R^V = 0.02454 (values quoted from memory of the Hardy–Towner analysis) lies in
  (0.94815, 0.94816), and 0.97373² lies in the same interval.
  The constant 2984.43 s = K/(2G_F²) is not derived here.
* `kinematic_factor`: `(m_K/m_π)·[(1 − m_μ²/m_K²)/(1 − m_μ²/m_π²)]² ∈ (17.66, 17.68)` with
  m_K = 493.677, m_π = 139.57039, m_μ = 105.6583755 MeV (given numbers).
* `rate_ratio`: from BR(K→μν) = 0.6356, τ_K = 12.380 ns, BR(π→μν) = 0.99988, τ_π = 26.033 ns
  (PDG values quoted from memory), `Γ_K/Γ_π ∈ (1.3367, 1.3368)`.
* `vus_from_kl2`: dividing by the kinematic factor and by 1 + δ_EM = 0.9931 gives
  `(|V_us| f_K / |V_ud| f_π)² ∈ (0.2759², 0.2761²)`; then with f_K/f_π = 1.1932 (lattice,
  quoted from memory) and |V_ud| = 0.97373: `0.276 · 0.97373/1.1932 ∈ (0.2252, 0.2253)`.
* Experimental axioms (PDG 2024 averages, published 1σ bars, quoted from memory):
  |V_ud| = 0.97373 ± 0.00031, |V_us| = 0.2243 ± 0.0008, |V_ub| = (3.82 ± 0.20) × 10⁻³.
  `unitarity_outside_one_sigma`: every point of the 1σ box has
  |V_ud|² + |V_us|² + |V_ub|² < 0.9995, so exact first-row unitarity lies outside the 1σ bars;
  `unitarity_two_sigma`: the 2σ box contains points on both sides of 1 (consistency at 2σ).
-/

namespace WikiPhysics.CabibboAngle

open WikiPhysics

theorem two_generation_cos :
    (0.9745 : ℝ) ^ 2 < 1 - 0.2243 ^ 2 ∧ 1 - (0.2243 : ℝ) ^ 2 < 0.9746 ^ 2 := by
  constructor <;> norm_num

theorem vud_from_superallowed :
    (0.94815 : ℝ) < 2984.43 / (3072.24 * (1 + 0.02454)) ∧
      2984.43 / (3072.24 * (1 + 0.02454)) < (0.94816 : ℝ) ∧
      (0.94815 : ℝ) < 0.97373 ^ 2 ∧ (0.97373 : ℝ) ^ 2 < 0.94816 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

def mK : ℝ := 493.677
def mpi : ℝ := 139.57039
def mmu : ℝ := 105.6583755

noncomputable def kin : ℝ := (mK / mpi) * ((1 - (mmu / mK) ^ 2) / (1 - (mmu / mpi) ^ 2)) ^ 2

theorem kinematic_factor : (17.66 : ℝ) < kin ∧ kin < 17.68 := by
  unfold kin mK mpi mmu; constructor <;> norm_num

noncomputable def rateRatio : ℝ := (0.6356 / 12.380e-9) / (0.99988 / 26.033e-9)

theorem rate_ratio : (1.3367 : ℝ) < rateRatio ∧ rateRatio < 1.3368 := by
  unfold rateRatio; constructor <;> norm_num

theorem vus_from_kl2 :
    (0.2759 : ℝ) ^ 2 < rateRatio / (kin * 0.9931) ∧ rateRatio / (kin * 0.9931) < (0.2761 : ℝ) ^ 2 ∧
      (0.2252 : ℝ) < 0.276 * 0.97373 / 1.1932 ∧ (0.276 : ℝ) * 0.97373 / 1.1932 < 0.2253 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;>
    (unfold rateRatio kin mK mpi mmu; norm_num)

axiom Vud : ℝ
axiom Vus : ℝ
axiom Vub : ℝ
def VudBar : Bar := pm 0.97373 0.00031
def VusBar : Bar := pm 0.2243 0.0008
def VubBar : Bar := pm 3.82e-3 0.20e-3
axiom Vud_bar : VudBar.mem Vud
axiom Vus_bar : VusBar.mem Vus
axiom Vub_bar : VubBar.mem Vub

theorem unitarity_outside_one_sigma : Vud ^ 2 + Vus ^ 2 + Vub ^ 2 < 0.9995 := by
  have h1 : (0.97373 - 0.00031 : ℝ) ≤ Vud ∧ Vud ≤ 0.97373 + 0.00031 := Vud_bar
  have h2 : (0.2243 - 0.0008 : ℝ) ≤ Vus ∧ Vus ≤ 0.2243 + 0.0008 := Vus_bar
  have h3 : (3.82e-3 - 0.20e-3 : ℝ) ≤ Vub ∧ Vub ≤ 3.82e-3 + 0.20e-3 := Vub_bar
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  obtain ⟨a3, b3⟩ := h3
  norm_num at a1 b1 a2 b2 a3 b3
  have s1 : Vud ^ 2 ≤ (0.97404 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s2 : Vus ^ 2 ≤ (0.2251 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s3 : Vub ^ 2 ≤ (0.00402 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  norm_num at s1 s2 s3
  linarith

theorem unitarity_two_sigma :
    (VudBar.lo - 0.00031 ≤ 0.97435 ∧ (0.97435 : ℝ) ≤ VudBar.hi + 0.00031 ∧
      VusBar.lo - 0.0008 ≤ 0.2259 ∧ (0.2259 : ℝ) ≤ VusBar.hi + 0.0008 ∧
      1 < (0.97435 : ℝ) ^ 2 + 0.2259 ^ 2 + 0.0038 ^ 2) ∧
    (VudBar.lo ≤ 0.97373 ∧ (0.97373 : ℝ) ^ 2 + 0.2243 ^ 2 + 0.00382 ^ 2 < 1) := by
  simp only [VudBar, VusBar, pm]
  norm_num

end WikiPhysics.CabibboAngle
