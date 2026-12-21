import WikiPhysics.Basic

/-!
# Timeline of cosmological theories — the baryon density of the universe

* Experimental axiom: the physical baryon density from the cosmic microwave background,
  Ω_b h² = 0.02237 ± 0.00015 (Planck 2018, TT,TE,EE+lowE+lensing; quoted 1σ).
* Within: the independent Big-Bang-nucleosynthesis value from the primordial deuterium abundance
  with the LUNA d(p,γ)³He rate, Ω_b h² = 0.02233 (Mossa et al. 2020, Nature 587, 210).
* Excluded: a universe closed by baryons alone (Ω_b = 1, i.e. Ω_b h² = h² = 0.454 for
  h = 0.674), and the pre-1995 nucleosynthesis estimate Ω_b h² ≈ 0.0125 (Walker et al. 1991).
* Calculation: baryon-to-photon ratio η = 2.734 × 10⁻⁸ · Ω_b h² (n_b = Ω_b ρ_c/m_p with
  ρ_c/h² = 1.8783 × 10⁻²⁶ kg/m³, and n_γ = 410.7 cm⁻³ for T = 2.72548 K) lies between 6.0 and
  6.2 × 10⁻¹⁰ for every value in the bar.
-/

namespace WikiPhysics.TimelineOfCosmologicalTheories

axiom Obh2 : ℝ
axiom planck2018 : (pm 0.02237 0.00015).mem Obh2

theorem bbn_luna_within_error_bar : (pm 0.02237 0.00015).mem (0.02233 : ℝ) := by
  constructor <;> norm_num

theorem baryon_closed_universe_excluded : ¬ (pm 0.02237 0.00015).mem (0.674 ^ 2 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem walker_1991_excluded : ¬ (pm 0.02237 0.00015).mem (0.0125 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Baryon-to-photon ratio, in units of 10⁻¹⁰. -/
noncomputable def eta10 : ℝ := 273.4 * Obh2

theorem eta_window : 6.0 < eta10 ∧ eta10 < 6.2 := by
  obtain ⟨h1, h2⟩ := planck2018
  change (0.02237 : ℝ) - 0.00015 ≤ Obh2 at h1
  change Obh2 ≤ (0.02237 : ℝ) + 0.00015 at h2
  unfold eta10; constructor <;> linarith

/-- Baryons make up only a few percent of the critical density: Ω_b = Ω_b h² / h². -/
theorem baryons_are_five_percent (h : ℝ) (h1 : 0.66 < h) (h2 : h < 0.75) :
    Obh2 / h ^ 2 < 0.06 := by
  obtain ⟨_, hb⟩ := planck2018
  change Obh2 ≤ (0.02237 : ℝ) + 0.00015 at hb
  have hh : 0 < h ^ 2 := by positivity
  rw [div_lt_iff₀ hh]; nlinarith

end WikiPhysics.TimelineOfCosmologicalTheories
