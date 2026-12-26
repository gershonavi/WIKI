import Mathlib

/-!
# Planck area

Theory: l_P² = ħG/c³ (ħ and c exact in SI); S_BH/k_B = A/(4 l_P²) = 4πGM²/(ħc) for
a Schwarzschild hole; LQG minimal area 4√3 π γ l_P² with γ = 0.2375 (theory, untested).

Experimental axiom: CODATA G = (6.67430 ± 0.00015) × 10⁻¹¹ m³ kg⁻¹ s⁻².
Results are propagation of this bar only.
-/

namespace WikiPhysics.PlanckArea

noncomputable section

def hbar : ℝ := 1.054571817e-34
def c : ℝ := 299792458

axiom G : ℝ
axiom G_bar : 6.67415e-11 ≤ G ∧ G ≤ 6.67445e-11

def lP2 : ℝ := hbar * G / c ^ 3

theorem lP2_within_error_bar : 2.6122e-70 ≤ lP2 ∧ lP2 ≤ 2.6124e-70 := by
  obtain ⟨h1, h2⟩ := G_bar
  unfold lP2 hbar c
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

/-- integrating dS = 8πG M k_B dM/(ħc) gives 4πGM²/(ħc), which equals A c³/(4Għ) -/
theorem entropy_area (G hb c M : ℝ) (hG : G ≠ 0) (hh : hb ≠ 0) (hc : c ≠ 0) :
    (16 * Real.pi * G ^ 2 * M ^ 2 / c ^ 4) * c ^ 3 / (4 * G * hb) = 4 * Real.pi * G * M ^ 2 / (hb * c) := by
  first | (field_simp; ring) | field_simp

/-- solar-mass black hole: S/k_B between 1.048e77 and 1.051e77 -/
theorem solar_entropy :
    1.048e77 < 4 * Real.pi * G * (1.98847e30) ^ 2 / (hbar * c) ∧
    4 * Real.pi * G * (1.98847e30) ^ 2 / (hbar * c) < 1.051e77 := by
  obtain ⟨h1, h2⟩ := G_bar
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  unfold hbar c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]

/-- LQG minimal area 4√3·π·0.2375 between 5.16 and 5.18 (in units of l_P²) -/
theorem lqg_min_area : 5.16 < 4 * Real.sqrt 3 * Real.pi * 0.2375 ∧ 4 * Real.sqrt 3 * Real.pi * 0.2375 < 5.18 := by
  have s1 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [show (1.732 : ℝ) = Real.sqrt (1.732 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt 3 < 1.7321 := by
    rw [show (1.7321 : ℝ) = Real.sqrt (1.7321 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  constructor <;> nlinarith [Real.pi_pos]

/-- one bit per 4 ln 2 Planck areas: 4 ln 2 between 2.772 and 2.773 -/
theorem bit_area : 2.772 < 4 * Real.log 2 ∧ 4 * Real.log 2 < 2.773 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

end

end WikiPhysics.PlanckArea
