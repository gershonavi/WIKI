import WikiPhysics.Basic

/-!
# Broad sheet glass — composition of sheet glass, and the physics of a blown cylinder

* Experimental axiom: Na₂O mass fraction of NIST SRM 1831 (soda-lime sheet glass),
  13.32 ± 0.05 % (certificate; 95 % combined uncertainty).
* Within (closure, a consistency check): Na₂O by difference, 100 % minus the other nine
  certified constituents (SiO₂ 73.08, CaO 8.20, MgO 3.51, Al₂O₃ 1.21, K₂O 0.33, SO₃ 0.25,
  Fe₂O₃ 0.087, FeO 0.025, TiO₂ 0.019), is 13.289 %.
* Excluded: the soda content of a medieval-type potash "forest" glass (Corning D, 1.20 %) —
  the glass of the article, made with bracken or wood ash — and of Roman natron glass
  (Corning B, 17.0 %).
* Calculations: K₂O/K₂CO₃ mass ratio (0.681–0.682); area of a 20 cm × 60 cm cylinder opened
  flat (0.376–0.378 m², with π bounds); Stokes rise speed of a 0.25 mm seed in a melt of
  300 Pa·s (3.9–4.0 mm per hour); prism deviation (n−1)θ of a 0.5 mm-in-50 mm wedge;
  birefringent retardation C σ t for C = 2.7 Brewster, 5 MPa, 2 mm (27 nm).
-/

namespace WikiPhysics.BroadSheetGlass

axiom na2o : ℝ
axiom nist_srm1831 : (pm 13.32 0.05).mem na2o

theorem closure_within_error_bar :
    (pm 13.32 0.05).mem (100 - (73.08 + 8.20 + 3.51 + 1.21 + 0.33 + 0.25 + 0.087 + 0.025 + 0.019)) := by
  constructor <;> norm_num

theorem forest_glass_excluded : ¬ (pm 13.32 0.05).mem (1.20 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem roman_natron_glass_excluded : ¬ (pm 13.32 0.05).mem (17.0 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem potash_to_oxide_ratio :
    (0.681 : ℝ) < 94.196 / 138.205 ∧ (94.196 : ℝ) / 138.205 < 0.682 := by
  constructor <;> norm_num

theorem opened_cylinder_area :
    0.376 < Real.pi * 0.2 * 0.6 ∧ Real.pi * 0.2 * 0.6 < 0.378 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- Stokes rise speed, mm per hour: 2 Δρ g r² / (9 η) × 3.6e6. -/
theorem stokes_rise_speed :
    3.9 < 2 * 2400 * 9.81 * (0.25e-3 : ℝ) ^ 2 / (9 * 300) * 3.6e6 ∧
      2 * 2400 * 9.81 * (0.25e-3 : ℝ) ^ 2 / (9 * 300) * 3.6e6 < 4.0 := by
  constructor <;> norm_num

/-- Deviation (rad) by a thin wedge of angle 0.5/50 rad with n = 1.52. -/
theorem wedge_deviation : (1.52 - 1 : ℝ) * (0.5 / 50) = 0.0052 := by norm_num

/-- Retardation (nm): 2.7e-12 Pa⁻¹ × 5 MPa × 2 mm. -/
theorem retardation_nm : (2.7e-12 : ℝ) * 5e6 * 2e-3 * 1e9 = 27 := by norm_num

end WikiPhysics.BroadSheetGlass
