import Mathlib

/-!
# Planck volume

Theory: l_P³ = (ħG/c³)^{3/2}; Planck density ρ_P = m_P/l_P³ = c⁵/(ħG²);
LQC critical density ρ_crit = √3/(32π²γ³) ρ_P with γ = 0.2375 (model, untested).

Experimental axiom: CODATA G = (6.67430 ± 0.00015) × 10⁻¹¹ (propagation only).
-/

namespace WikiPhysics.PlanckVolume

noncomputable section

def hbar : ℝ := 1.054571817e-34
def c : ℝ := 299792458

axiom G : ℝ
axiom G_bar : 6.67415e-11 ≤ G ∧ G ≤ 6.67445e-11

/-- (l_P³)² = (ħG/c³)³ -/
def lP3sq : ℝ := (hbar * G / c ^ 3) ^ 3

theorem lP2_bounds : 2.6122e-70 ≤ hbar * G / c ^ 3 ∧ hbar * G / c ^ 3 ≤ 2.6124e-70 := by
  obtain ⟨h1, h2⟩ := G_bar
  unfold hbar c
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

/-- l_P³ = √((ħG/c³)³) lies between 4.2218e-105 and 4.2225e-105 m³ -/
theorem lP3_within_error_bar :
    4.2218e-105 ≤ Real.sqrt lP3sq ∧ Real.sqrt lP3sq ≤ 4.2225e-105 := by
  obtain ⟨a1, a2⟩ := lP2_bounds
  have lo : (2.6122e-70 : ℝ) ^ 3 ≤ lP3sq := by
    unfold lP3sq; exact pow_le_pow_left₀ (by norm_num) a1 3
  have hi : lP3sq ≤ (2.6124e-70 : ℝ) ^ 3 := by
    unfold lP3sq; exact pow_le_pow_left₀ (by linarith) a2 3
  constructor
  · rw [show (4.2218e-105 : ℝ) = Real.sqrt ((4.2218e-105) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [show (4.2225e-105 : ℝ) = Real.sqrt ((4.2225e-105) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-- (m_P/l_P³)² = (ħc/G)(c³/(ħG))³ = (c⁵/(ħG²))² -/
theorem density_identity (hb c G : ℝ) (hh : hb ≠ 0) (hG : G ≠ 0) :
    (hb * c / G) * (c ^ 3 / (hb * G)) ^ 3 = (c ^ 5 / (hb * G ^ 2)) ^ 2 := by
  first | (field_simp; ring) | field_simp

/-- Planck density c⁵/(ħG²) between 5.154e96 and 5.156e96 kg/m³ -/
theorem planck_density : 5.154e96 < c ^ 5 / (hbar * G ^ 2) ∧ c ^ 5 / (hbar * G ^ 2) < 5.156e96 := by
  obtain ⟨h1, h2⟩ := G_bar
  have g2l : (6.67415e-11 : ℝ) ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have g2h : G ^ 2 ≤ (6.67445e-11 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have hpos : 0 < hbar * G ^ 2 := by unfold hbar; positivity
  unfold hbar c at *
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- LQC: √3/(32π²γ³) with γ = 0.2375 between 0.40 and 0.42 -/
theorem lqc_critical :
    0.40 < Real.sqrt 3 / (32 * Real.pi ^ 2 * 0.2375 ^ 3) ∧ Real.sqrt 3 / (32 * Real.pi ^ 2 * 0.2375 ^ 3) < 0.42 := by
  have s1 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [show (1.732 : ℝ) = Real.sqrt (1.732 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt 3 < 1.7321 := by
    rw [show (1.7321 : ℝ) = Real.sqrt (1.7321 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hpos : 0 < 32 * Real.pi ^ 2 * 0.2375 ^ 3 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ hpos]; nlinarith [Real.pi_pos]

end

end WikiPhysics.PlanckVolume
