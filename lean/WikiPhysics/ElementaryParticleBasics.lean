import WikiPhysics.Basic

/-!
# Elementary particle — חלקיק יסודי

* `statistics`, `exclusion`, `neutron_decay`.
* `count_61`: 36 quarks, 12 leptons, 8 gluons and 5 more. `charges_cancel`, `proton_charge`.
* `generations`: N_ν = 499.3/83.984/1.991 from the published partial widths of the Z.
* `muon_lifetime`: G_F² m⁵/(192 π³) gives 2.187 μs, written as a bound on 1/τ. `tau_lifetime`: scaling with the fifth power of the mass.
* `yukawa_top`, `yukawa_electron`, `proton_mass_share`, `weak_range`, `resolution`.

**Experimental axioms (published bars, PDG 2025):** Γ_inv = 499.3 ± 1.5 MeV, Γ_ℓ = 83.984 ± 0.086 MeV, N_ν = 2.9963 ± 0.0074 (LEP, corrected 2020),
τ lifetime (2.903 ± 0.005)·10⁻¹³ s.
* `three_from_widths`: the interval of the two widths gives 2.97 < N_ν < 3.00 for the ratio 1.991, so the nearest integer is 3.
* `three_within_error_bar`: 3 lies inside 2.9963 ± 0.0074; `two_and_four_outside`.
* `tau_two_sigma`: the simple scaling gives 2.910·10⁻¹³ s, outside one and inside two standard deviations.

**From memory:** the masses of quarks and leptons, G_F, the branching ratio 0.1782 and the τ lifetime.
-/

namespace WikiPhysics.ElementaryParticleBasics

noncomputable section

axiom Ginv : ℝ
axiom Ginv_bar : (pm 499.3 1.5).mem Ginv
axiom Glep : ℝ
axiom Glep_bar : (pm 83.984 0.086).mem Glep
axiom Nnu : ℝ
axiom Nnu_bar : (pm 2.9963 0.0074).mem Nnu
/-- in units of 10⁻¹³ s -/
axiom tauTau : ℝ
axiom tauTau_bar : (pm 2.903 0.005).mem tauTau

theorem count_61 : 6 * 3 * 2 + 6 * 2 + 8 + 5 = 61 ∧ 12 + 5 = 17 := by norm_num

/-- two particles in two states: 4 labelled, 3 symmetric and 1 antisymmetric arrangement -/
theorem statistics : 2 ^ 2 = 4 ∧ Nat.choose (2 + 1) 2 = 3 ∧ Nat.choose 2 2 = 1 := by decide

/-- ψ = −ψ forces ψ = 0 -/
theorem exclusion (psi : ℂ) (h : psi = -psi) : psi = 0 := by
  have h2 : (2 : ℂ) * psi = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact h3

theorem neutron_decay : (0 : ℤ) = 1 + (-1) + 0 ∧ (0 : ℤ) = 0 + 1 + (-1) := by norm_num

theorem charges_cancel : 3 * ((2 : ℚ) / 3 - 1 / 3) + (-1) + 0 = 0 := by norm_num

theorem proton_charge : (2 : ℚ) / 3 + 2 / 3 - 1 / 3 = 1 ∧ (2 : ℚ) / 3 - 1 / 3 - 1 / 3 = 0 := by norm_num

theorem generations : (2.985 : ℝ) < 499.3 / 83.984 / 1.991 ∧ (499.3 : ℝ) / 83.984 / 1.991 < 2.987 := by constructor <;> norm_num

theorem three_from_widths : 2.97 < Ginv / (Glep * 1.991) ∧ Ginv / (Glep * 1.991) < 3.00 := by
  obtain ⟨a1, a2⟩ := Ginv_bar
  obtain ⟨b1, b2⟩ := Glep_bar
  dsimp only [pm] at a1 a2 b1 b2
  have h : 0 < Glep * 1.991 := by linarith
  constructor
  · rw [lt_div_iff₀ h]; linarith
  · rw [div_lt_iff₀ h]; linarith

theorem three_within_error_bar : (pm 2.9963 0.0074).mem 3 := by dsimp only [Bar.mem, pm]; constructor <;> norm_num

theorem two_and_four_outside : ¬ (pm 2.9963 0.0074).mem 2 ∧ ¬ (pm 2.9963 0.0074).mem 4 := by
  dsimp only [Bar.mem, pm]
  constructor
  · intro h; have := h.1; norm_num at this
  · intro h; have := h.2; norm_num at this

/-- lifetime in μs: 192 π³ ħ/(G_F² m⁵), with ħ = 6.582119569e-25 GeV s -/
theorem muon_lifetime : (2.18 : ℝ) < 192 * Real.pi ^ 3 * 6.582119569e-25 / ((1.1663788e-5) ^ 2 * 0.1056583755 ^ 5) * 1e6 ∧
    192 * Real.pi ^ 3 * 6.582119569e-25 / ((1.1663788e-5) ^ 2 * 0.1056583755 ^ 5) * 1e6 < (2.19 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h1 : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have h2 : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := pow_lt_pow_left₀ p2 (by positivity) (by norm_num)
  have e1 : 192 * Real.pi ^ 3 * 6.582119569e-25 / ((1.1663788e-5) ^ 2 * 0.1056583755 ^ 5) * 1e6 =
      Real.pi ^ 3 * (192 * 6.582119569e-25 / ((1.1663788e-5) ^ 2 * 0.1056583755 ^ 5) * 1e6) := by ring
  have c1 : (0.07054 : ℝ) < 192 * 6.582119569e-25 / ((1.1663788e-5) ^ 2 * 0.1056583755 ^ 5) * 1e6 := by norm_num
  have c2 : 192 * 6.582119569e-25 / ((1.1663788e-5) ^ 2 * 0.1056583755 ^ 5) * 1e6 < (0.07055 : ℝ) := by norm_num
  rw [e1]
  constructor
  · calc (2.18 : ℝ) < 3.1415 ^ 3 * 0.07054 := by norm_num
      _ < _ := by
        apply mul_lt_mul h1 c1.le (by norm_num) (by positivity)
  · calc _ < (3.1416 : ℝ) ^ 3 * 0.07055 := by
          apply mul_lt_mul h2 c2.le (by linarith) (by positivity)
      _ < 2.19 := by norm_num

/-- in units of 10⁻¹³ s -/
def tauPred : ℝ := 0.1782 * 2.1969811e-6 * (105.6583755 / 1776.93) ^ 5 * 1e13

theorem tau_lifetime : (2.909 : ℝ) < tauPred ∧ tauPred < 2.911 := by unfold tauPred; constructor <;> norm_num

theorem tau_two_sigma : 2.903 + 0.005 < tauPred ∧ tauPred < 2.903 + 2 * 0.005 := by
  obtain ⟨a, b⟩ := tau_lifetime
  constructor <;> linarith

/-- √2 bracketed by 1.41421 and 1.41422 -/
theorem yukawa_top : (0.99 : ℝ) < 1.41421 * 172.57 / 246.22 ∧ (1.41422 : ℝ) * 172.57 / 246.22 < 1.00 := by constructor <;> norm_num

theorem yukawa_electron : (2.9e-6 : ℝ) < 1.41421 * 0.51099895e-3 / 246.22 ∧ (1.41422 : ℝ) * 0.51099895e-3 / 246.22 < 3.0e-6 := by constructor <;> norm_num

theorem proton_mass_share : (0.009 : ℝ) < (2 * 2.16 + 4.70) / 938.272 ∧ ((2 * 2.16 + 4.70) / 938.272 : ℝ) < 0.010 := by constructor <;> norm_num

/-- fm -/
theorem weak_range : (2.4e-3 : ℝ) < 0.197327 / 80.3692 ∧ (0.197327 : ℝ) / 80.3692 < 2.5e-3 := by constructor <;> norm_num

theorem resolution : (0.197327 : ℝ) / 1000 * 1e-15 < 2e-19 := by norm_num

end

end WikiPhysics.ElementaryParticleBasics
