import WikiPhysics.Basic

/-!
# Crown glass (window) — spinning a viscous disk

* Experimental axiom: NIST SRM 717a, certified log₁₀ η = 4.00 ± 0.16 (η in Pa·s) at 932 °C —
  the stiff end of the range in which a crown is spun open. (A third row of the same
  certificate; rows 1555 °C and 1065 °C are used in `AnnealingGlass` and `Caneworking`.)
* Within: the independent low-temperature Fulcher fit, extrapolated, gives 3.998 (a genuine
  cross-check); the certified high-temperature equation gives 4.0009 (consistency only).
* Excluded: the working-point row (3.00), the softening point (6.6).
* Calculations (model): rim acceleration ω²r at 2 rev/s and r = 0.75 m (118–119 m/s², about
  12 g, with π bounds); Emslie–Bonner–Peck thinning time from 5 to 2 mm at η = 10³ Pa·s
  (415–416 s); mass of a 1.5 m disk 2 mm thick (8.8 kg, π bounds); the rim fraction outside
  the 0.3 m bullseye (84 %).
-/

namespace WikiPhysics.CrownGlassWindow

axiom logEta932 : ℝ
axiom srm717a_932 : (pm 4.00 0.16).mem logEta932

theorem low_temperature_fit_within_error_bar :
    (pm 4.00 0.16).mem (-3.012 + 5495.3 / (932 - 148.1)) := by
  constructor <;> norm_num

theorem certified_fit_within_error_bar :
    (pm 4.00 0.16).mem (-2.5602 + 4852.2 / (932 - 192.462)) := by
  constructor <;> norm_num

theorem working_point_row_excluded : ¬ (pm 4.00 0.16).mem (3.00 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem softening_point_excluded : ¬ (pm 4.00 0.16).mem (6.6 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- ω = 2π·2 rad/s; a = ω² r with r = 0.75 m. -/
theorem rim_acceleration :
    118 < (2 * Real.pi * 2) ^ 2 * 0.75 ∧ (2 * Real.pi * 2) ^ 2 * 0.75 < 119 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Emslie–Bonner–Peck: t = 3η/(4ρω²h₀²)·((h₀/h)² − 1), here written with ω² = 16π². -/
theorem thinning_time :
    415 < 3 * 1e3 / (4 * 2400 * (16 * Real.pi ^ 2) * 25e-6) * ((5 / 2 : ℝ) ^ 2 - 1) ∧
      3 * 1e3 / (4 * 2400 * (16 * Real.pi ^ 2) * 25e-6) * ((5 / 2 : ℝ) ^ 2 - 1) < 416 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 4 * 2400 * (16 * Real.pi ^ 2) * 25e-6 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem disk_mass :
    8.83 < Real.pi * 0.75 ^ 2 * 0.002 * 2500 ∧ Real.pi * 0.75 ^ 2 * 0.002 * 2500 < 8.84 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- The π cancels in the area ratio of the annulus 0.3–0.75 m to the whole disk. -/
theorem rim_fraction : ((0.75 : ℝ) ^ 2 - 0.3 ^ 2) / 0.75 ^ 2 = 0.84 := by norm_num

end WikiPhysics.CrownGlassWindow
