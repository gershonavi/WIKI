import WikiPhysics.Basic

/-!
# Microgram (מיקרוגרם)

* 1 μg = 10⁻⁶ g = 10⁻⁹ kg; 1 mg = 1000 μg — a misread "μ" as "m" is a thousandfold error.
* The obsolete "mcg" = millicentigram = 10⁻³ · 10⁻² g = 10 μg.
* One microgram of carbon-12 contains N_A·10⁻⁶/12 ≈ 5.02 × 10¹⁶ atoms.
* A water droplet 0.1 mm across weighs about half a microgram.
* Kibble balance (NRC, 2017): h = (6.626070133 ± 0.000000060) × 10⁻³⁴ J s — about 9 μg per
  kilogram. The exact 2019 SI value lies inside; a 50 μg error in the kilogram is excluded.
-/

namespace WikiPhysics.Microgram

open Real

theorem microgram_in_kg : (1e-6 : ℝ) * 1e-3 = 1e-9 := by norm_num

theorem milli_over_micro : (1e-3 : ℝ) / 1e-6 = 1000 := by norm_num

theorem millicentigram : (1e-3 : ℝ) * 1e-2 = 10 * 1e-6 := by norm_num

theorem atoms_in_1ug_C12 : 5.01e16 < NA * 1e-6 / 12 ∧ NA * 1e-6 / 12 < 5.02e16 := by
  unfold NA; constructor <;> norm_num

/-- (4/3)π(5 × 10⁻⁵ m)³ × 1000 kg/m³, in micrograms. -/
theorem droplet_mass :
    0.52 < 4 / 3 * π * (5e-5) ^ 3 * 1000 * 1e9 ∧ 4 / 3 * π * (5e-5) ^ 3 * 1000 * 1e9 < 0.53 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-! ## Kibble balance -/

axiom h_NRC : ℝ
axiom h_NRC_bar : (pm 6.626070133e-34 0.000000060e-34).mem h_NRC

theorem SI_h_within_error_bar : (pm 6.626070133e-34 0.000000060e-34).mem h := by
  unfold Bar.mem pm h; constructor <;> norm_num

/-- Relative resolution 6.0 × 10⁻⁴²/6.626 × 10⁻³⁴ ≈ 9.06 × 10⁻⁹, i.e. about 9 μg per kg. -/
theorem resolution_ug_per_kg :
    (9e-9 : ℝ) * 6.626070133e-34 < 0.000000060e-34 ∧
      (0.000000060e-34 : ℝ) < 9.1e-9 * 6.626070133e-34 := by
  constructor <;> norm_num

/-- A kilogram wrong by 50 μg would shift h by 5 × 10⁻⁸ relative: excluded. -/
theorem fifty_ug_drift_excluded : ¬ (pm 6.626070133e-34 0.000000060e-34).mem (h * (1 + 5e-8)) := by
  unfold Bar.mem pm h; norm_num

end WikiPhysics.Microgram
