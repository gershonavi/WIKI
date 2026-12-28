import WikiPhysics.Basic

/-!
# Radionuclide (רדיונוקליד)

Exact statements:
* `decay_law`: `N₀ e^{-kt}` satisfies `N' = -kN`; `half_life`: it halves after `log 2 / k`;
* `activation`: `P(1-e^{-kt})/k` satisfies `N' = P - kN`; `saturation`: 50 %, 75 %, 87.5 % after 1, 2, 3 half-lives;
* `secular`: equal activities give `N₂/N₁ = T₂/T₁`; `counts`: the table of nuclide classes adds up.

Experiment (one axiom):
* `T_Ra` with `T_Ra_bar`: half-life of ²²⁶Ra, 1600 ± 7 years (Chisté and Bé, LNHB 2007, as quoted in the NIST
  certificate SRM 4967A; standard uncertainty).
* `radium_activity`: for every half-life in the bar one gram of ²²⁶Ra has between 3.64e10 and 3.68e10 decays per second.
* `curie_outside_error_bar`: so the conventional curie, 3.7e10, is slightly more than the activity of a gram of radium.
  The atomic mass 226.0254 is used as an exact input.

Worked numbers: polonium and radium in uranium, smoke detector, potassium in the body, carbon dating. The half-lives and
abundances used there are tabulated values without bars.
-/

namespace WikiPhysics.Radionuclide

noncomputable section

open Real

theorem exp_decay (k t : ℝ) : HasDerivAt (fun t => exp (-k * t)) (-k * exp (-k * t)) t := by
  have h0 : HasDerivAt (fun t : ℝ => -k * t) (-k) t := by
    simpa using (hasDerivAt_id t).const_mul (-k)
  convert h0.exp using 1; ring

theorem decay_law (N₀ k t : ℝ) : HasDerivAt (fun t => N₀ * exp (-k * t)) (-k * (N₀ * exp (-k * t))) t := by
  have h := (exp_decay k t).const_mul N₀
  convert h using 1; ring

theorem half_life (N₀ k : ℝ) (hk : k ≠ 0) : N₀ * exp (-k * (log 2 / k)) = N₀ / 2 := by
  have e : -k * (log 2 / k) = -log 2 := by field_simp
  rw [e, exp_neg, exp_log (by norm_num)]
  ring

theorem activation (P k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun t => P / k * (1 - exp (-k * t))) (P - k * (P / k * (1 - exp (-k * t)))) t := by
  have h := ((exp_decay k t).const_sub 1).const_mul (P / k)
  convert h using 1
  field_simp
  ring

theorem saturation : (1 - (1 / 2) ^ 1 : ℝ) = 0.5 ∧ (1 - (1 / 2) ^ 2 : ℝ) = 0.75 ∧ (1 - (1 / 2) ^ 3 : ℝ) = 0.875 := by
  norm_num

theorem secular (N₁ N₂ T₁ T₂ : ℝ) (h1 : T₁ ≠ 0) (h2 : T₂ ≠ 0) (hN : N₁ ≠ 0)
    (h : log 2 / T₁ * N₁ = log 2 / T₂ * N₂) : N₂ / N₁ = T₂ / T₁ := by
  have hl : log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h3 : N₁ * T₂ = N₂ * T₁ := by
    field_simp at h
    linarith
  rw [div_eq_div_iff hN h1]
  linarith

theorem counts : 90 + 56 + 105 = 251 ∧ 251 + 35 + 62 + 638 = 986 ∧ 35 + 62 + 638 = 735 := by norm_num

/-! ## Radium -/

axiom T_Ra : ℝ
axiom T_Ra_bar : (1593 : ℝ) ≤ T_Ra ∧ T_Ra ≤ (1607 : ℝ)

/-- decays per second of `m` grams of a nuclide of molar mass `M` g/mol and half-life `T` years -/
def activity (m M T : ℝ) : ℝ := log 2 * (m / M * NA) / (T * 31557600)

theorem radium_activity : (3.64e10 : ℝ) < activity 1 226.0254 T_Ra ∧ activity 1 226.0254 T_Ra < (3.68e10 : ℝ) := by
  obtain ⟨h1, h2⟩ := T_Ra_bar
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have n1 : (2.6643e21 : ℝ) < 1 / 226.0254 * NA := by unfold NA; norm_num
  have n2 : 1 / 226.0254 * NA < (2.6644e21 : ℝ) := by unfold NA; norm_num
  have hT : (0 : ℝ) < T_Ra * 31557600 := by linarith
  unfold activity
  constructor
  · rw [lt_div_iff₀ hT]
    have : (0.6931 : ℝ) * 2.6643e21 < log 2 * (1 / 226.0254 * NA) := by
      apply mul_lt_mul'' (by linarith) n1 <;> norm_num
    have k : (3.64e10 : ℝ) * (1607 * 31557600) < 0.6931 * 2.6643e21 := by norm_num
    linarith
  · rw [div_lt_iff₀ hT]
    have p : (0 : ℝ) < 1 / 226.0254 * NA := by linarith
    have : log 2 * (1 / 226.0254 * NA) < (0.69315 : ℝ) * 2.6644e21 := by
      apply mul_lt_mul'' (by linarith) n2 (by linarith) p.le
    have k : (0.69315 : ℝ) * 2.6644e21 < 3.68e10 * (1593 * 31557600) := by norm_num
    linarith

theorem curie_outside_error_bar : activity 1 226.0254 T_Ra < (3.7e10 : ℝ) := by
  have := radium_activity.2
  linarith

/-! ## Worked numbers -/

theorem polonium_in_uranium : (8.4e-11 : ℝ) < 138.4 / 365.25 / 4.468e9 ∧
    (138.4 / 365.25 / 4.468e9 : ℝ) < (8.6e-11 : ℝ) := by norm_num

theorem radium_in_uranium : (3.5e-7 : ℝ) < 1600 / 4.468e9 ∧ (1600 / 4.468e9 : ℝ) < (3.6e-7 : ℝ) := by norm_num

theorem smoke_detector : (3.6e4 : ℝ) < activity 0.29e-6 241.06 432.6 ∧
    activity 0.29e-6 241.06 432.6 < (3.75e4 : ℝ) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  unfold activity NA
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    norm_num at l1 l2 ⊢
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    norm_num at l1 l2 ⊢
    linarith

theorem carbon_dating : ((1 / 2) ^ 2 : ℝ) = 0.25 ∧ (2 * 5700 : ℝ) = 11400 := by norm_num

end

end WikiPhysics.Radionuclide
