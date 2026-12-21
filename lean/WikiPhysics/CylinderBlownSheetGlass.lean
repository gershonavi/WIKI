import WikiPhysics.Basic

/-!
# Cylinder blown sheet glass — flattening a split cylinder, and the Crystal Palace

* Experimental axiom: softening point (η = 10^6.6 Pa·s) of NIST SRM 717a, 719 ± 5 °C. This is
  an *information value* of the certificate, not a certified one — stated honestly.
* Within: the certified high-temperature Fulcher equation solved for log₁₀ η = 6.6 gives
  722.2 °C — an extrapolation below the certified range, so a real (if modest) check. The
  low-temperature fit gives 719.8 °C (consistency: the information values come from it).
* Excluded: the annealing point (513 °C), the strain point (470 °C), the working point
  (1065 °C).
* Calculations: sheet area of a 0.35 m × 1.5 m cylinder (1.64–1.66 m², π bounds); viscous
  sag rate 5ρgL⁴/(96 η t²) of a 0.5 m, 2 mm span at η = 10⁹ Pa·s (19.1–19.2 mm/s); the
  Crystal Palace: 293,655 panes of 49 × 10 inches = 999,242.7 square feet, and their mass at
  1/16 inch and 2.5 g/cm³ (368–369 t).
-/

namespace WikiPhysics.CylinderBlownSheetGlass

axiom tSoft : ℝ
axiom srm717a_softening_info : (pm 719 5).mem tSoft

theorem certified_fit_extrapolated_within_error_bar :
    (pm 719 5).mem (192.462 + 4852.2 / (6.6 + 2.5602)) := by
  constructor <;> norm_num

theorem low_temperature_fit_within_error_bar :
    (pm 719 5).mem (148.1 + 5495.3 / (6.6 + 3.012)) := by
  constructor <;> norm_num

theorem annealing_point_excluded : ¬ (pm 719 5).mem (513 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem strain_point_excluded : ¬ (pm 719 5).mem (470 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem working_point_excluded : ¬ (pm 719 5).mem (1065 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem cylinder_sheet_area :
    1.64 < Real.pi * 0.35 * 1.5 ∧ Real.pi * 0.35 * 1.5 < 1.66 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- Sag rate (mm/s): 5 ρ g L⁴ / (96 η t²), ρ = 2400, L = 0.5 m, t = 2 mm, η = 10⁹ Pa·s. -/
theorem sag_rate_1e9 :
    19.1 < 5 * 2400 * 9.81 * (0.5 : ℝ) ^ 4 / (96 * 1e9 * 0.002 ^ 2) * 1000 ∧
      5 * 2400 * 9.81 * (0.5 : ℝ) ^ 4 / (96 * 1e9 * 0.002 ^ 2) * 1000 < 19.2 := by
  constructor <;> norm_num

theorem crystal_palace_square_feet :
    (999242 : ℝ) < 293655 * 49 * 10 / 144 ∧ (293655 : ℝ) * 49 * 10 / 144 < 999243 := by
  constructor <;> norm_num

theorem crystal_palace_mass_tonnes :
    368 < (293655 : ℝ) * 49 * 10 / 144 * 0.09290304 * 1.5875e-3 * 2500 / 1000 ∧
      (293655 : ℝ) * 49 * 10 / 144 * 0.09290304 * 1.5875e-3 * 2500 / 1000 < 369 := by
  constructor <;> norm_num

end WikiPhysics.CylinderBlownSheetGlass
