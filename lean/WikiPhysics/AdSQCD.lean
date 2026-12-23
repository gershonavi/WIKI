import WikiPhysics.Basic

/-!
# AdS/QCD — jet quenching, the KSS bound, Regge slope, hard-wall scale

* Experimental axiom: JET Collaboration (Burke et al., Phys. Rev. C 90, 014909 (2014)):
  for a 10 GeV quark jet at RHIC (T = 370 MeV), q̂ = 1.2 ± 0.3 GeV²/fm.
* Excluded (theory outside the bar): the strong-coupling N = 4 SYM result
  (Liu–Rajagopal–Wiedemann 2006) q̂ = κ √λ T³ with κ = π^{3/2} Γ(3/4)/Γ(5/4) ≈ 7.528
  (κ evaluated numerically, not proved here), with λ = 6π (α_s = 0.5, N_c = 3) gives
  q̂ ≥ 8.3 GeV²/fm at T = 370 MeV; even λ = 5.5 gives ≥ 4.3. Both lie outside the bar.
  This is the honest record of a known tension, not a confirmation.
* Numbers: ħ/(4πk_B) ∈ [6.078, 6.079]·10⁻¹³ K s (the KSS value of η/s);
  155 MeV ≈ 1.80·10¹² K; the radiation-era time at T = 155 MeV with g* = 17.25 is ≈ 2.4·10⁻⁵ s,
  not 10⁻¹¹ s; the hard-wall cutoff from m_ρ = 2.405/z_m is 1/z_m ≈ 0.322 GeV;
  string tension 1/(2πα′) with α′ = 0.915 GeV⁻² is ≈ 0.174 GeV².
-/

namespace WikiPhysics.AdSQCD

def jetRHIC : Bar := ⟨1.2 - 0.3, 1.2 + 0.3⟩

axiom qhatRHIC : ℝ
axiom qhat_measured : jetRHIC.mem qhatRHIC

/-- Any q̂ of at least 1.6 GeV²/fm is outside the JET RHIC bar. -/
theorem large_excluded (q : ℝ) (hq : 1.6 ≤ q) : ¬ jetRHIC.mem q := by
  rintro ⟨_, h⟩
  have h' : q ≤ 1.2 + 0.3 := h
  linarith

theorem ads_lambda_6pi_value :
    (8.3 : ℝ) ≤ 7.528 * Real.sqrt (6 * Real.pi) * 0.37 ^ 3 / 0.19733 := by
  have hp := Real.pi_gt_d2
  have hs : (4.3 : ℝ) ≤ Real.sqrt (6 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem ads_lambda_6pi_excluded :
    ¬ jetRHIC.mem (7.528 * Real.sqrt (6 * Real.pi) * 0.37 ^ 3 / 0.19733) :=
  large_excluded _ (by linarith [ads_lambda_6pi_value])

theorem ads_lambda_5p5_excluded :
    ¬ jetRHIC.mem (7.528 * Real.sqrt 5.5 * 0.37 ^ 3 / 0.19733) := by
  apply large_excluded
  have hs : (2.3 : ℝ) ≤ Real.sqrt 5.5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem kss_value :
    (6.078e-13 : ℝ) * (4 * Real.pi * 1.380649e-23) ≤ 1.054571817e-34 ∧
    (1.054571817e-34 : ℝ) ≤ 6.079e-13 * (4 * Real.pi * 1.380649e-23) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem deconfinement_kelvin :
    (1.79e12 : ℝ) ≤ 155e6 * 1.602176634e-19 / 1.380649e-23 ∧
    (155e6 * 1.602176634e-19 / 1.380649e-23 : ℝ) ≤ 1.81e12 := by
  constructor <;> norm_num

/-- t ≈ 2.42/√g* · (1 MeV/T)² s with √17.25 ∈ [4.15, 4.16]. -/
theorem qcd_epoch_time :
    (2.4e-5 : ℝ) ≤ 2.42 / 4.16 / 155 ^ 2 ∧ (2.42 / 4.15 / 155 ^ 2 : ℝ) ≤ 2.5e-5 ∧
    (4.15 : ℝ) ^ 2 ≤ 17.25 ∧ (17.25 : ℝ) ≤ 4.16 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem hard_wall_scale :
    (0.322 : ℝ) ≤ 0.77526 / 2.405 ∧ (0.77526 / 2.405 : ℝ) ≤ 0.323 := by
  constructor <;> norm_num

theorem string_tension :
    (0.173 : ℝ) * (2 * Real.pi * 0.915) ≤ 1 ∧ 1 ≤ (0.175 : ℝ) * (2 * Real.pi * 0.915) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

end WikiPhysics.AdSQCD
