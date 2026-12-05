import WikiPhysics.Basic

/-!
# Particle statistics (סטטיסטיקת חלקיקים)

* Counting N particles in g states: Maxwell–Boltzmann (labelled) gᴺ, Bose–Einstein C(N+g−1, N),
  Fermi–Dirac C(g, N). Two particles in two states: 4, 3, 1; two particles in four states: 16, 10, 6.
  Probability of sharing a state: 1/2, 2/3, 0.
* Electrons in copper (n = 8.47·10²⁸ m⁻³, 300 K): (nλ³)² = n²h⁶/(2πmkT)³ > 10⁶, i.e. nλ³ > 1000 — fully degenerate.
* Free-electron Sommerfeld coefficient γ = π² N_A k² / (2E_F) with E_F = 7.03 eV lies in (0.502, 0.504) mJ/(mol K²).
  Measured γ(Cu) = 0.695 ± 0.005 mJ/(mol K²): the free-electron value is within a factor 1.4 (effective mass
  1.37–1.39); the classical (3/2)R = 12.47 J/(mol K) electronic heat capacity at 1 K is excluded.
* Ideal Bose gas with the density of liquid ⁴He (145 kg/m³): T_c = π·c·(n/2.612)^{2/3},
  c = 2ħ²/(m k); T_c ∈ (3.13, 3.14) K, against the observed λ-point 2.17 K.
-/

namespace WikiPhysics.ParticleStatistics

def wMB (g N : ℕ) : ℕ := g ^ N
def wBE (g N : ℕ) : ℕ := Nat.choose (N + g - 1) N
def wFD (g N : ℕ) : ℕ := Nat.choose g N

theorem two_in_two : wMB 2 2 = 4 ∧ wBE 2 2 = 3 ∧ wFD 2 2 = 1 := by decide
theorem two_in_four : wMB 4 2 = 16 ∧ wBE 4 2 = 10 ∧ wFD 4 2 = 6 := by decide

theorem share_probabilities : (2 : ℚ) / 4 = 1 / 2 ∧ (2 : ℚ) / 3 = 2 / 3 ∧ (0 : ℚ) / 1 = 0 := by norm_num

theorem copper_degenerate :
    1e6 * (2 * Real.pi * 9.1093837e-31 * 1.380649e-23 * 300) ^ 3 < (8.47e28) ^ 2 * (6.62607015e-34) ^ 6 := by
  have p2 := Real.pi_lt_d6
  have p0 := Real.pi_pos
  have h1 : (2 * Real.pi * 9.1093837e-31 * 1.380649e-23 * 300) ^ 3 <
      (2 * 3.141593 * 9.1093837e-31 * 1.380649e-23 * 300) ^ 3 :=
    pow_lt_pow_left₀ (by nlinarith) (by positivity) (by norm_num)
  have h2 : (1e6 : ℝ) * (2 * 3.141593 * 9.1093837e-31 * 1.380649e-23 * 300) ^ 3 <
      (8.47e28) ^ 2 * (6.62607015e-34) ^ 6 := by norm_num
  nlinarith

theorem sommerfeld_gamma :
    0.502e-3 < Real.pi ^ 2 * 6.02214076e23 * (1.380649e-23) ^ 2 / (2 * (7.03 * 1.602176634e-19)) ∧
    Real.pi ^ 2 * 6.02214076e23 * (1.380649e-23) ^ 2 / (2 * (7.03 * 1.602176634e-19)) < 0.504e-3 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 2 * (7.03 * 1.602176634e-19) := by norm_num
  have q1 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

axiom gamma_Cu : ℝ
axiom gamma_Cu_bar : (pm 0.695e-3 0.005e-3).mem gamma_Cu

theorem effective_mass_ratio (g : ℝ) (hg : (pm 0.695e-3 0.005e-3).mem g) (γ0 : ℝ)
    (h1 : 0.502e-3 < γ0) (h2 : γ0 < 0.504e-3) : 1.36 < g / γ0 ∧ g / γ0 < 1.41 := by
  obtain ⟨a1, a2⟩ := hg
  norm_num at a1 a2
  have hp : 0 < γ0 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem classical_electron_heat_excluded : ¬ (pm 0.695e-3 0.005e-3).mem (1.5 * 8.314462618 * 1) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

noncomputable def cHe : ℝ := 2 * (1.054571817e-34) ^ 2 / (6.6464731e-27 * 1.380649e-23)
noncomputable def nHe : ℝ := 145 / (4.002602 * 1.66053907e-27)

theorem helium_bec (T : ℝ) (hT : 0 < T) (h : T ^ 3 = Real.pi ^ 3 * cHe ^ 3 * (nHe / 2.612) ^ 2) :
    3.13 < T ∧ T < 3.14 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have q1 : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have q2 : Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 := pow_lt_pow_left₀ p2 (by positivity) (by norm_num)
  have hc : (0 : ℝ) < cHe ^ 3 * (nHe / 2.612) ^ 2 := by unfold cHe nHe; positivity
  have lo : (3.13 : ℝ) ^ 3 < 3.141592 ^ 3 * (cHe ^ 3 * (nHe / 2.612) ^ 2) := by unfold cHe nHe; norm_num
  have hi : 3.141593 ^ 3 * (cHe ^ 3 * (nHe / 2.612) ^ 2) < (3.14 : ℝ) ^ 3 := by unfold cHe nHe; norm_num
  have e : T ^ 3 = Real.pi ^ 3 * (cHe ^ 3 * (nHe / 2.612) ^ 2) := by rw [h]; ring
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ hT.le hn 3
    nlinarith
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 3
    nlinarith

end WikiPhysics.ParticleStatistics
