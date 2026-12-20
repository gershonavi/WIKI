import WikiPhysics.Basic

/-!
# List of physicists — the gravitational redshift of Sirius B (Eddington, Adams, Chandrasekhar)

* Experimental axiom: Joyce, Barstow, Holberg, Bond, Casewell & Burleigh (2018, MNRAS 481,
  2361) measured the gravitational redshift of the white dwarf Sirius B with the Hubble Space
  Telescope, differentially against Sirius A: v = 80.65 ± 0.77 km/s (quoted 1σ).
* Theory: in the weak-field limit the redshift expressed as a velocity is v = GM/(Rc).
  With GM☉/(R☉ c) = 636.31 m/s, the dynamical mass M = 1.018 M☉ (Bond et al. 2017) and
  R = 0.008098 R☉, v_GR = 79.99 km/s — inside the bar.
* Excluded: Newtonian physics (no redshift, 0), and the historical value 19 km/s of Adams (1925),
  which seemed to confirm Eddington's 1924 prediction of 20 km/s (also excluded) — both rested on a
  radius about three times too large.
* Consequence: for the fixed radius, the redshift alone gives a mass between 1.016 and 1.037 M☉.
-/

namespace WikiPhysics.ListOfPhysicists

/-- Gravitational redshift of Sirius B, km/s. -/
axiom vRed : ℝ
axiom joyce2018 : (pm 80.65 0.77).mem vRed

/-- GR prediction in km/s: (GM☉/R☉c) · (M/M☉)/(R/R☉). -/
noncomputable def vGR : ℝ := 0.63631 * 1.018 / 0.008098

theorem gr_within_error_bar : (pm 80.65 0.77).mem vGR := by
  unfold vGR; constructor <;> norm_num

theorem newton_excluded : ¬ (pm 80.65 0.77).mem (0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem adams_1925_excluded : ¬ (pm 80.65 0.77).mem (19 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem eddington_1924_excluded : ¬ (pm 80.65 0.77).mem (20 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Mass (in solar masses) inferred from the redshift for R = 0.008098 R☉. -/
noncomputable def massFromRedshift : ℝ := vRed * 0.008098 / 0.63631

theorem mass_window : 1.016 < massFromRedshift ∧ massFromRedshift < 1.037 := by
  obtain ⟨h1, h2⟩ := joyce2018
  change (80.65 : ℝ) - 0.77 ≤ vRed at h1
  change vRed ≤ (80.65 : ℝ) + 0.77 at h2
  unfold massFromRedshift
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.ListOfPhysicists
