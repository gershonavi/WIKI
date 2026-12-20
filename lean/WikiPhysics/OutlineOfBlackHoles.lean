import WikiPhysics.Basic

/-!
# Outline of black holes — Schwarzschild precession of the star S2 around Sgr A*

* Experimental axiom: GRAVITY Collaboration (2020, A&A 636, L5) measured the in-plane
  precession of the orbit of S2 around the black hole Sgr A* and expressed it as a fraction of the
  general-relativistic (Schwarzschild) value: f_SP = 1.10 ± 0.19. The bar is the quoted 1σ
  uncertainty.
* Within: general relativity, f_SP = 1.
* Excluded: Newtonian gravity (f_SP = 0, a closed Kepler ellipse) and Nordström's scalar theory
  (f_SP = −1/6, the same factor that it predicts for Mercury).
* Calculation: the GR precession per orbit Δφ = 6πGM/(c²a(1−e²)), in arcminutes
  64800 · r_g / (a(1−e²)), with M = 4.261 × 10⁶ M☉ (r_g = GM/c² = 6.2919 × 10⁹ m),
  a = 1034.96 AU, e = 0.884649 — between 12.1 and 12.2 arcmin.
* Calculation: Hawking temperature of a one-solar-mass black hole, ħc³/(8πGMk_B),
  between 6.1 × 10⁻⁸ and 6.2 × 10⁻⁸ K, far below the 2.725 K of the cosmic microwave background.
-/

namespace WikiPhysics.OutlineOfBlackHoles

axiom fSP : ℝ
axiom gravity2020 : (pm 1.10 0.19).mem fSP

theorem gr_within_error_bar : (pm 1.10 0.19).mem (1 : ℝ) := by
  constructor <;> norm_num [pm]

theorem newton_excluded : ¬ (pm 1.10 0.19).mem (0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num [pm] at h

theorem nordstrom_excluded : ¬ (pm 1.10 0.19).mem (-(1 / 6) : ℝ) := by
  rintro ⟨h, _⟩; norm_num [pm] at h

/-- The measured value is positive: the orbit precesses forward, as in GR. -/
theorem precession_prograde : 0 < fSP := by
  obtain ⟨h, _⟩ := gravity2020
  change (1.10 : ℝ) - 0.19 ≤ fSP at h
  linarith

/-- GR precession of S2 per orbit, in arcminutes (π cancels against 180·60/π). -/
noncomputable def s2PrecessionArcmin : ℝ :=
  64800 * 6291899125 / (1034.96085 * 149597870700 * (1 - 0.884649 ^ 2))

theorem s2_precession_window : 12.1 < s2PrecessionArcmin ∧ s2PrecessionArcmin < 12.2 := by
  unfold s2PrecessionArcmin
  constructor <;> norm_num

/-- ħc³/(8 G M☉ k_B) in kelvin; the Hawking temperature is this divided by π. -/
noncomputable def hawkingK : ℝ :=
  1.054571817e-34 * 299792458 ^ 3 / (8 * 6.67430e-11 * 1.98892e30 * 1.380649e-23)

theorem hawking_solar_window :
    6.1e-8 < hawkingK / Real.pi ∧ hawkingK / Real.pi < 6.2e-8 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hK1 : (1.9379e-7 : ℝ) < hawkingK := by unfold hawkingK; norm_num
  have hK2 : hawkingK < (1.9380e-7 : ℝ) := by unfold hawkingK; norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hpi]; nlinarith
  · rw [div_lt_iff₀ hpi]; nlinarith

theorem hawking_colder_than_cmb : hawkingK / Real.pi < 2.725 := by
  have := hawking_solar_window.2; linarith

end WikiPhysics.OutlineOfBlackHoles
