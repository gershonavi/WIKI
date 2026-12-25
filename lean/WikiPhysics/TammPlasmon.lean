import WikiPhysics.Basic

/-!
# Tamm plasmon (פלזמון טאם)

No experimental axiom. The refractive indices 3.5 and 2.9 (GaAs/AlAs-like), the design wavelength
900 nm and the Drude metal of the figure are model input numbers.

Exact checks:
* quarter-wave layers at 900 nm: `λ/(4n)` = 64.29 nm (n = 3.5) and 77.59 nm (n = 2.9); the
  shortened first layer `0.6 λ/(4n₁)` is 38.57 nm;
* Bragg mirror of 20 pairs on a substrate of index 3.5, seen from air: the admittance
  `Y = (n₁/n₂)^{40} n_s` gives the peak reflectance `((Y − 1)/(Y + 1))²`, between 0.9993 and 0.9994;
* the stop-band width in the small-contrast form `(4λ₀/π)(n₁ − n₂)/(n₁ + n₂)` is between 107.4
  and 107.5 nm;
-/

namespace WikiPhysics.TammPlasmon

open Real

theorem quarter_waves :
    64.28 < (900 : ℝ) / (4 * 3.5) ∧ (900 : ℝ) / (4 * 3.5) < 64.29 ∧
      77.58 < (900 : ℝ) / (4 * 2.9) ∧ (900 : ℝ) / (4 * 2.9) < 77.59 ∧
      38.57 < 0.6 * ((900 : ℝ) / (4 * 3.5)) ∧ 0.6 * ((900 : ℝ) / (4 * 3.5)) < 38.58 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem bragg_reflectance :
    0.9993 < (((35 / 29 : ℝ) ^ 40 * 3.5 - 1) / ((35 / 29 : ℝ) ^ 40 * 3.5 + 1)) ^ 2 ∧
      (((35 / 29 : ℝ) ^ 40 * 3.5 - 1) / ((35 / 29 : ℝ) ^ 40 * 3.5 + 1)) ^ 2 < 0.9994 := by
  constructor <;> norm_num

theorem stop_band :
    107.4 < 4 * 900 / π * ((3.5 - 2.9) / (3.5 + 2.9)) ∧ 4 * 900 / π * ((3.5 - 2.9) / (3.5 + 2.9)) < 107.5 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  have e1 : 4 * 900 / π * ((3.5 - 2.9) / (3.5 + 2.9)) = 337.5 / π := by
    rw [div_mul_eq_mul_div]; norm_num
  rw [e1]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.TammPlasmon
