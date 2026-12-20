import WikiPhysics.Basic

/-!
# List of common physics notations — Z₀, the impedance of free space

* Experimental axiom: Z₀ = 376.730313668 ± 0.000000057 Ω (CODATA 2018). Since 2019 it is a
  measured quantity (it equals μ₀c, and μ₀ is fixed by the measured fine-structure constant);
  the bar is the stated standard uncertainty.
* Within: μ₀c with the CODATA 2018 μ₀ = 1.25663706212 × 10⁻⁶ N/A² (a consistency check).
* Excluded: the pre-2019 exact value 4π × 10⁻⁷ · c = 376.730313461… Ω, and the engineering
  shorthand Z₀ ≈ 120π Ω.
* Worked numbers: the relations behind a few entries of the list — ħ = h/2π, τ = 2π,
  1 barn = 10⁻²⁸ m², and the conversion of the Stefan–Boltzmann law σT⁴ at 5772 K.
-/

namespace WikiPhysics.ListOfCommonPhysicsNotations

/-- The impedance of free space, in ohm. -/
axiom Z0 : ℝ
axiom codata_2018 : (pm 376.730313668 0.000000057).mem Z0

theorem mu0_c_within_error_bar : (pm 376.730313668 0.000000057).mem (1.25663706212e-6 * 299792458 : ℝ) := by
  constructor <;> norm_num

theorem old_exact_value_excluded : ¬ (pm 376.730313668 0.000000057).mem (4 * Real.pi * 1e-7 * 299792458) := by
  have hp := Real.pi_lt_d20
  rintro ⟨h, _⟩
  change (376.730313668 : ℝ) - 0.000000057 ≤ 4 * Real.pi * 1e-7 * 299792458 at h
  nlinarith

theorem one_twenty_pi_excluded : ¬ (pm 376.730313668 0.000000057).mem (120 * Real.pi) := by
  have hp := Real.pi_gt_d6
  rintro ⟨_, h⟩
  change 120 * Real.pi ≤ (376.730313668 : ℝ) + 0.000000057 at h
  nlinarith

/-- 120π differs from Z₀ by more than 0.25 Ω (about 0.07 %). -/
theorem one_twenty_pi_off : 0.25 < 120 * Real.pi - Z0 := by
  have hp := Real.pi_gt_d6
  obtain ⟨_, h⟩ := codata_2018
  change Z0 ≤ (376.730313668 : ℝ) + 0.000000057 at h
  nlinarith

/-- ħ = h/(2π) with h = 6.62607015 × 10⁻³⁴ J·s: between 1.05457 and 1.05458 × 10⁻³⁴. -/
theorem hbar_value : 1.05457e-34 < 6.62607015e-34 / (2 * Real.pi) ∧
    6.62607015e-34 / (2 * Real.pi) < (1.05458e-34 : ℝ) := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- τ = 2π lies between 6.28318 and 6.28319. -/
theorem tau_value : (6.28318 : ℝ) < 2 * Real.pi ∧ 2 * Real.pi < 6.28319 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  constructor <;> linarith

/-- One barn is 100 fm²: 10⁻²⁸ m² = (10⁻¹⁴ m)². -/
theorem barn : ((1e-14 : ℚ)) ^ 2 = 1e-28 := by norm_num

/-- The Sun's surface (5772 K) radiates σT⁴ with σ = 5.670374419 × 10⁻⁸ W m⁻² K⁻⁴:
between 62.9 and 63.0 MW per square metre. -/
theorem solar_surface_flux : (62.9e6 : ℚ) < 5.670374419e-8 * 5772 ^ 4 ∧ (5.670374419e-8 : ℚ) * 5772 ^ 4 < 63.0e6 := by
  constructor <;> norm_num

end WikiPhysics.ListOfCommonPhysicsNotations
