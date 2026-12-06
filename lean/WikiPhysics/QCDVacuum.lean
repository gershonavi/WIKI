import WikiPhysics.Basic

/-!
# QCD vacuum (ריק QCD)

Experimental (lattice) axiom: the chiral condensate per flavour, Σ^{1/3} = 272 ± 5 MeV
(FLAG Review 2021, N_f = 2+1, MS-bar at 2 GeV), where Σ = −⟨q̄q⟩.

* Gell-Mann–Oakes–Renner: Σ = m_π² f² / (m_u + m_d), with m_π = 134.98 MeV, chiral-limit f = 86.2 MeV,
  m_u + m_d = 6.98 MeV: Σ between 268³ and 270³ MeV³, inside the bar. A perturbative vacuum (Σ = 0) is excluded.
* Goldstone counting: N_f² − 1 = 3 (N_f = 2) and 8 (N_f = 3).
* Goldberger–Treiman: g_A M_N / f_π = 1.2754 · 938.92 / 92.1 between 13.00 and 13.01; against g_πNN = 13.1
  the discrepancy is below 1%.
* Witten–Veneziano: χ = f_π²/6 · (m_η′² + m_η² − 2m_K²) between 178⁴ and 180⁴ MeV⁴.
* String tension √σ = 440 MeV: σ between 981 and 982 MeV/fm, i.e. between 1.57·10⁵ and 1.58·10⁵ N.
* Trace anomaly: ε_vac = −(9/32)⟨(α_s/π)G²⟩ with ⟨(α_s/π)G²⟩ = 0.012 GeV⁴ gives |ε_vac| between 0.241⁴ and 0.242⁴ GeV⁴.
-/

namespace WikiPhysics.QCDVacuum

/-- Σ^{1/3} in MeV (FLAG 2021). -/
axiom Sigma13 : ℝ
axiom Sigma13_measured : (pm 272 5).mem Sigma13

noncomputable def gmor : ℝ := 134.98 ^ 2 * 86.2 ^ 2 / 6.98

theorem gmor_bounds : (268 : ℝ) ^ 3 < gmor ∧ gmor < (270 : ℝ) ^ 3 := by
  unfold gmor; constructor <;> norm_num

lemma lt_of_pow3 {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : x ^ 3 < a ^ 3) : x < a := by
  by_contra hc
  push_neg at hc
  have := pow_le_pow_left₀ ha hc 3
  linarith

/-- The GMOR value of Σ^{1/3} lies inside the lattice error bar. -/
theorem gmor_within_error_bar (s : ℝ) (hs : 0 ≤ s) (h : s ^ 3 = gmor) : (pm 272 5).mem s := by
  obtain ⟨b1, b2⟩ := gmor_bounds
  have l : (268 : ℝ) < s := lt_of_pow3 (by norm_num) hs (by rw [h]; exact b1)
  have u : s < 270 := lt_of_pow3 hs (by norm_num) (by rw [h]; exact b2)
  constructor
  · show (272 : ℝ) - 5 ≤ s; linarith
  · show s ≤ (272 : ℝ) + 5; linarith

/-- A perturbative (empty) vacuum has no condensate: excluded. -/
theorem perturbative_vacuum_excluded : ¬ (pm 272 5).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem goldstone_count : (2 : ℕ) ^ 2 - 1 = 3 ∧ (3 : ℕ) ^ 2 - 1 = 8 := by norm_num

theorem goldberger_treiman : (13.00 : ℝ) < 1.2754 * 938.92 / 92.1 ∧ 1.2754 * 938.92 / 92.1 < (13.01 : ℝ) ∧
    ((13.1 : ℝ) - 1.2754 * 938.92 / 92.1) / 13.1 < 0.01 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem witten_veneziano : (178 : ℝ) ^ 4 < 92.1 ^ 2 / 6 * (957.78 ^ 2 + 547.862 ^ 2 - 2 * 495.644 ^ 2) ∧
    92.1 ^ 2 / 6 * (957.78 ^ 2 + 547.862 ^ 2 - 2 * 495.644 ^ 2) < (180 : ℝ) ^ 4 := by
  constructor <;> norm_num

theorem string_tension : (981 : ℝ) < 440 ^ 2 / 197.327 ∧ (440 : ℝ) ^ 2 / 197.327 < 982 ∧
    (1.57e5 : ℝ) < 440 ^ 2 / 197.327 * 1.602176634e-13 / 1e-15 ∧
    (440 : ℝ) ^ 2 / 197.327 * 1.602176634e-13 / 1e-15 < 1.58e5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem vacuum_energy : (0.241 : ℝ) ^ 4 < 9 / 32 * 0.012 ∧ (9 / 32 * 0.012 : ℝ) < 0.242 ^ 4 := by
  constructor <;> norm_num

end WikiPhysics.QCDVacuum
