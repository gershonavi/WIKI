import WikiPhysics.Basic

/-!
# Test particle — Mercury's perihelion as a test-particle geodesic

* Experimental axiom: anomalous perihelion advance of Mercury, 42.985 ± 0.061 ″/century
  (Krasinsky et al., Celest. Mech. Dyn. Astron. 55, 1 (1993), as tabulated by Pireaux, Rozelot & Godier,
  Astrophys. Space Sci. 284, 1159 (2003)).
* Theory: test particle on a Schwarzschild geodesic, Δφ = 6πGM/(c²a(1−e²)) per orbit; in arcseconds per
  century the π cancels: 6 · 648000 · GM/(c²a(1−e²)) · (36525/P) = 42.981.
* Excluded: Newtonian test particle (0), Nordström scalar gravity (−1/6 of GR), no space curvature (γ = 0: 1/3 of GR).
* Worked numbers: ISCO double root at r = 6M, image-charge correction for a test charge, lunar tide, ISS speed.
-/

namespace WikiPhysics.TestParticle

/-- Krasinsky et al. 1993: 42.985 ± 0.061 arcsec per century. -/
axiom mercury_anomaly : ℝ
axiom mercury_measured : (pm 42.985 0.061).mem mercury_anomaly

noncomputable def gr_advance : ℝ :=
  3888000 * 1.32712440018e20 / (c ^ 2 * 5.7909050e10 * (1 - 0.205630 ^ 2)) * (36525 / 87.9691)

theorem gr_bounds : 42.98 < gr_advance ∧ gr_advance < 42.99 := by
  unfold gr_advance c; constructor <;> norm_num

theorem gr_within_error_bar : (pm 42.985 0.061).mem gr_advance := by
  obtain ⟨h1, h2⟩ := gr_bounds; constructor <;> norm_num <;> linarith

theorem newton_excluded : ¬ (pm 42.985 0.061).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem nordstrom_excluded : ¬ (pm 42.985 0.061).mem (-(1 / 6) * gr_advance) := by
  obtain ⟨g1, g2⟩ := gr_bounds
  rintro ⟨h1, _⟩; change (42.985 : ℝ) - 0.061 ≤ -(1 / 6) * gr_advance at h1; linarith

theorem no_curvature_excluded : ¬ (pm 42.985 0.061).mem (1 / 3 * gr_advance) := by
  obtain ⟨g1, g2⟩ := gr_bounds
  rintro ⟨h1, _⟩; change (42.985 : ℝ) - 0.061 ≤ 1 / 3 * gr_advance at h1; linarith

/-- Circular orbits: V' = 0 ⇔ M r² − L² r + 3 M L² = 0; at L² = 12 M² it is M (r − 6M)², a double root (ISCO). -/
theorem isco_double_root (M r : ℝ) : M * r ^ 2 - 12 * M ^ 2 * r + 3 * M * (12 * M ^ 2) = M * (r - 6 * M) ^ 2 := by
  ring

theorem image_charge_coefficient :
    (0.05 : ℝ) / 0.1 ^ 3 - 0.05 * 0.1 / (0.1 ^ 2 - 0.05 ^ 2) ^ 2 = 50 - 800 / 9 ∧ (50 : ℝ) - 800 / 9 = -350 / 9 := by
  constructor <;> norm_num

theorem lunar_tide : 1.100e-6 < 2 * 4.9048695e12 * 6.371e6 / (3.844e8 : ℝ) ^ 3 ∧
    2 * 4.9048695e12 * 6.371e6 / (3.844e8 : ℝ) ^ 3 < 1.101e-6 := by
  constructor <;> norm_num

theorem iss_speed : 7661 < Real.sqrt (3.986004418e14 / 6.791e6) ∧ Real.sqrt (3.986004418e14 / 6.791e6) < 7662 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end WikiPhysics.TestParticle
