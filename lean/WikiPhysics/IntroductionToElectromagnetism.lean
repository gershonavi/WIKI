import WikiPhysics.Basic

/-!
# Introduction to electromagnetism — the magnetic constant after 2019

* Experimental axiom: the vacuum magnetic permeability,
  μ₀ = 1.25663706212(19) × 10⁻⁶ N/A² (CODATA 2018). Since the 2019 redefinition of the SI,
  μ₀ is a measured quantity; the ± 0.19 × 10⁻¹⁵ is its stated standard uncertainty, which
  comes from the measured fine-structure constant α.
* Within: μ₀ = 2αh/(e²c) with α = 7.2973525693 × 10⁻³ and the exact h, e, c of the SI
  (a consistency check of how μ₀ is obtained).
* Excluded: the pre-2019 exact value 4π × 10⁻⁷, which lies 3.6 standard uncertainties away
  (but within 4 of them).
* Worked numbers: Coulomb's force between two 1 μC charges 1 cm apart, the ratio of the
  electric to the gravitational attraction in hydrogen, the drift speed in a copper wire,
  the radius of an electron's circle in a 1 T field, a parallel-plate capacitor, and the
  force between two parallel wires (the old definition of the ampere).
-/

namespace WikiPhysics.IntroductionToElectromagnetism

/-- The vacuum magnetic permeability, in N/A². -/
axiom mu0 : ℝ
axiom codata_2018 : (pm 1.25663706212e-6 0.00000000019e-6).mem mu0

/-- μ₀ = 2αh/(e²c). -/
noncomputable def muFromAlpha : ℝ := 2 * 7.2973525693e-3 * 6.62607015e-34 / ((1.602176634e-19) ^ 2 * 299792458)

theorem alpha_relation_within_error_bar : (pm 1.25663706212e-6 0.00000000019e-6).mem muFromAlpha := by
  unfold muFromAlpha; constructor <;> norm_num

theorem old_si_value_excluded : ¬ (pm 1.25663706212e-6 0.00000000019e-6).mem (4 * Real.pi * 1e-7) := by
  have hp := Real.pi_lt_d20
  rintro ⟨h, _⟩
  change (1.25663706212e-6 : ℝ) - 0.00000000019e-6 ≤ 4 * Real.pi * 1e-7 at h
  linarith

/-- The old value lies within four standard uncertainties. -/
theorem old_si_value_within_four_sigma : (pm 1.25663706212e-6 (4 * 0.00000000019e-6)).mem (4 * Real.pi * 1e-7) := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  constructor
  · change (1.25663706212e-6 : ℝ) - 4 * 0.00000000019e-6 ≤ 4 * Real.pi * 1e-7; linarith
  · change 4 * Real.pi * 1e-7 ≤ (1.25663706212e-6 : ℝ) + 4 * 0.00000000019e-6; linarith

/-- Coulomb: two 1 μC charges 1 cm apart repel with about 89.9 N. -/
theorem coulomb_example : (89.8 : ℝ) < 8.9875517923e9 * 1e-6 * 1e-6 / (1e-2) ^ 2 ∧
    8.9875517923e9 * 1e-6 * 1e-6 / (1e-2 : ℝ) ^ 2 < 89.9 := by
  constructor <;> norm_num

/-- In hydrogen the electric attraction exceeds the gravitational one by more than 2.26 × 10³⁹. -/
theorem electric_over_gravity :
    (2.26e39 : ℝ) < 8.9875517923e9 * (1.602176634e-19) ^ 2 / (6.6743e-11 * 9.1093837e-31 * 1.67262192e-27) := by
  norm_num

/-- Drift speed I/(n e A) for 1 A in a 1 mm² copper wire (n = 8.5 × 10²⁸ m⁻³):
between 73 and 74 μm/s. -/
theorem drift_speed : (7.3e-5 : ℝ) < 1 / (8.5e28 * 1.602176634e-19 * 1e-6) ∧
    1 / (8.5e28 * 1.602176634e-19 * 1e-6 : ℝ) < 7.4e-5 := by
  constructor <;> norm_num

/-- An electron at 10⁶ m/s in 1 T circles with radius m v/(e B) between 5.68 and 5.69 μm. -/
theorem cyclotron_radius : (5.68e-6 : ℝ) < 9.1093837e-31 * 1e6 / (1.602176634e-19 * 1) ∧
    9.1093837e-31 * 1e6 / (1.602176634e-19 * 1 : ℝ) < 5.69e-6 := by
  constructor <;> norm_num

/-- A 1 m² parallel-plate capacitor with a 1 mm gap: C = ε₀A/d ≈ 8.85 nF; at 100 V it stores
½CV² between 44.2 and 44.3 μJ. -/
theorem capacitor_energy : (44.2e-6 : ℝ) < 1 / 2 * (8.8541878128e-12 * 1 / 1e-3) * 100 ^ 2 ∧
    1 / 2 * (8.8541878128e-12 * 1 / 1e-3 : ℝ) * 100 ^ 2 < 44.3e-6 := by
  constructor <;> norm_num

/-- Two parallel wires 1 m apart with 1 A each: F/L = μ₀I²/(2π d) = 2 × 10⁻⁷ N/m with the old μ₀. -/
theorem old_ampere_definition : 4 * Real.pi * 1e-7 * 1 * 1 / (2 * Real.pi * 1) = (2e-7 : ℝ) := by
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  try ring

end WikiPhysics.IntroductionToElectromagnetism
