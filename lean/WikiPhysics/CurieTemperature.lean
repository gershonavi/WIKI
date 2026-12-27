import WikiPhysics.Basic

/-!
# Curie temperature — טמפרטורת קירי

* `mean_field_Tc`: a nonzero solution of s = (2zJS(S+1)/(3kT)) s forces kT = 2zJS(S+1)/3.
* `iron_field`: B_eff ≈ 1165 T; `iron_exchange`: J ≈ 8.4 meV.
* `near_Tc`: a nonzero solution of the cubic truncation satisfies m² = 3t²(1 − t).
* `chain_entropy`: for N > exp(2J/kT) a domain wall lowers the free energy of the Ising chain.
* `onsager_condition`: T_C = 2J/(k log(1+√2)) is the solution of sinh(2J/kT) = 1.

**Experimental axioms**: critical exponents of nickel, β = 0.378 ± 0.004, γ = 1.34 ± 0.01, δ = 4.58 ± 0.05 (Kouvel and Comly 1968,
published bars, entered from memory). `mean_field_excluded`, `ising2D_excluded`: β = 1/2 and β = 1/8 lie outside the bar.
`scaling_within_error_bar`: 1 + γ/β from the central values lies in the bar of δ.

**Not checked:** Onsager's solution, the two-dimensional domain-wall argument, the specific-heat jump, table values of T_C.
-/

namespace WikiPhysics.CurieTemperature

noncomputable section

theorem mean_field_Tc (z J S kT s : ℝ) (hk : kT ≠ 0) (hs : s ≠ 0) (h : s = 2 * z * J * S * (S + 1) / (3 * kT) * s) :
    kT = 2 * z * J * S * (S + 1) / 3 := by
  have h1 : 2 * z * J * S * (S + 1) / (3 * kT) = 1 := by
    have : (2 * z * J * S * (S + 1) / (3 * kT) - 1) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · linarith
    · exact absurd h2 hs
  have h3 : (3 * kT) ≠ 0 := mul_ne_zero three_ne_zero hk
  rw [div_eq_one_iff_eq h3] at h1
  linarith

theorem iron_field : |3 * kB * 1043 / (2 * 9.27401e-24 * 2) - 1165| < 1 := by
  unfold kB; rw [abs_lt]; constructor <;> norm_num

theorem iron_exchange : |3 * (kB * 1043 / e) / (2 * 8 * 2) - 8.43e-3| < 1e-5 := by
  unfold kB e; rw [abs_lt]; constructor <;> norm_num

theorem near_Tc (m t : ℝ) (hm : m ≠ 0) (ht : t ≠ 0) (h : m = m / t - m ^ 3 / (3 * t ^ 3)) :
    m ^ 2 = 3 * t ^ 2 * (1 - t) := by
  have h1 : m * (3 * t ^ 3) = 3 * t ^ 2 * m - m ^ 3 := by
    have h2 : (m / t - m ^ 3 / (3 * t ^ 3)) * (3 * t ^ 3) = 3 * t ^ 2 * m - m ^ 3 := by
      first | (field_simp; ring) | field_simp
    rw [← h2, ← h]
  have h3 : m * (m ^ 2 - 3 * t ^ 2 * (1 - t)) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 hm
  · linarith

theorem chain_entropy (J kT N : ℝ) (hk : 0 < kT) (h : Real.exp (2 * J / kT) < N) :
    2 * J - kT * Real.log N < 0 := by
  have hN : 0 < N := lt_trans (Real.exp_pos _) h
  have h1 : 2 * J / kT < Real.log N := (Real.lt_log_iff_exp_lt hN).mpr h
  rw [div_lt_iff₀ hk] at h1
  linarith

theorem approx_table : (0.1732 : ℝ) ^ 2 < 3 * (1 - 0.99) ∧ (3 : ℝ) * (1 - 0.99) < 0.1733 ^ 2 := by
  constructor <;> norm_num

/-- the critical coupling K = log(1+√2)/2 satisfies sinh(2K) = 1 -/
theorem onsager_condition : Real.sinh (Real.log (1 + Real.sqrt 2)) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < 1 + Real.sqrt 2 := by positivity
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp]
  have h3 : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    rw [inv_eq_one_div, div_eq_iff hp.ne']
    linear_combination -h2
  rw [h3]; ring

axiom beta_Ni : ℝ
/-- 0.378 ± 0.004 -/
axiom beta_Ni_bar : (pm 0.378 0.004).mem beta_Ni
axiom delta_Ni : ℝ
/-- 4.58 ± 0.05 -/
axiom delta_Ni_bar : (pm 4.58 0.05).mem delta_Ni

theorem mean_field_excluded : beta_Ni < 1 / 2 := by
  obtain ⟨_, b⟩ := beta_Ni_bar
  simp only [pm] at b
  linarith

theorem ising2D_excluded : 1 / 8 < beta_Ni := by
  obtain ⟨a, _⟩ := beta_Ni_bar
  simp only [pm] at a
  linarith

theorem scaling_within_error_bar : (pm 4.58 0.05).mem (1 + 1.34 / 0.378) := by
  constructor <;> norm_num [pm]

theorem curie_depth : ((585 : ℝ) - 15) / 25 = 22.8 := by norm_num

end

end WikiPhysics.CurieTemperature
