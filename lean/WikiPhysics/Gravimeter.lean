import Mathlib

/-!
# Gravimeter — גרבימטר

* `three_points`: x₃ − 2x₂ + x₁ = gτ² for any start position and velocity.
* `atom_phase`: k_eff g T² = 1.58e6 rad for the worked numbers.
* `fringe_count`: g T²/λ lies between 619 000 and 620 000.
* `free_air_gradient`: 2g/R lies between 0.308 and 0.309 mGal per metre.
* `bouguer_slab`: 2πGρ lies between 0.1118 and 0.1121 mGal per metre.
* `cavity`: the 2 m cavity at 5 m depth gives 23 to 25 microgal.
* `half_width`: (1 + 0.766²)³ < 4 < (1 + 0.767²)³, i.e. the half-width is 0.766 z.
* `lunar_tide`: between 1.09e-6 and 1.11e-6 m/s².
* `same_fall_within_error_bar`: equal acceleration of atoms and mirror is inside the measured interval.

Experimental axiom: difference between an atom gravimeter and an optical one, 4.3 ± 6.4 microgal
(Merlet et al., Metrologia 2010, published bar, quoted from memory). Other numbers are rounded inputs.
-/

namespace WikiPhysics.Gravimeter

noncomputable section

open Real

def pos (x0 v0 g t : ℝ) : ℝ := x0 + v0 * t + 1 / 2 * g * t ^ 2

theorem three_points (x0 v0 g t s : ℝ) :
    pos x0 v0 g (t + 2 * s) - 2 * pos x0 v0 g (t + s) + pos x0 v0 g t = g * s ^ 2 := by
  unfold pos; ring

theorem atom_phase : (1.57e6 : ℝ) < 1.61e7 * 9.8 * 0.1 ^ 2 ∧
    1.61e7 * 9.8 * 0.1 ^ 2 < (1.58e6 : ℝ) := by constructor <;> norm_num

theorem fringe_count : (619000 : ℝ) < 9.8 * 0.2 ^ 2 / 633e-9 ∧
    9.8 * 0.2 ^ 2 / 633e-9 < (620000 : ℝ) := by constructor <;> norm_num

/-- 1 mGal = 1e-5 m/s² -/
theorem free_air_gradient : (0.308 : ℝ) < 2 * 9.82 / 6.371e6 / 1e-5 ∧
    2 * 9.82 / 6.371e6 / 1e-5 < (0.309 : ℝ) := by constructor <;> norm_num

theorem bouguer_slab : (0.1118 : ℝ) < 2 * π * 6.6743e-11 * 2670 / 1e-5 ∧
    2 * π * 6.6743e-11 * 2670 / 1e-5 < (0.1121 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem cavity : (23e-8 : ℝ) < 4 / 3 * π * 2 ^ 3 * 2670 * 6.6743e-11 / 5 ^ 2 ∧
    4 / 3 * π * 2 ^ 3 * 2670 * 6.6743e-11 / 5 ^ 2 < (25e-8 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem half_width : (1 + (0.766 : ℝ) ^ 2) ^ 3 < 4 ∧ (4 : ℝ) < (1 + 0.767 ^ 2) ^ 3 := by
  constructor <;> norm_num

theorem lunar_tide : (1.09e-6 : ℝ) < 2 * 4.9028e12 * 6.371e6 / 3.844e8 ^ 3 ∧
    2 * 4.9028e12 * 6.371e6 / 3.844e8 ^ 3 < (1.11e-6 : ℝ) := by constructor <;> norm_num

/-- extension of a spring balance: Δx = (m/k) Δg, with τ² = 4π² m/k -/
theorem spring_sensitivity (m k tau dg : ℝ) (h : tau ^ 2 = 4 * π ^ 2 * (m / k)) :
    m / k * dg = tau ^ 2 / (4 * π ^ 2) * dg := by
  have := Real.pi_ne_zero
  rw [h, mul_div_cancel_left₀ _ (by positivity)]

axiom diffAtomMirror : ℝ
/-- atom minus optical gravimeter, microgal: 4.3 ± 6.4 -/
axiom diffAtomMirror_bar : |diffAtomMirror - 4.3| ≤ 6.4

theorem same_fall_within_error_bar : |(0 : ℝ) - 4.3| ≤ 6.4 := by
  rw [abs_le]; constructor <;> norm_num

/-- a relative difference above 1.1e-8 of g = 9.81e8 microgal is excluded -/
theorem equivalence_bound : |diffAtomMirror| / 9.81e8 < 1.1e-8 := by
  have b := abs_le.mp diffAtomMirror_bar
  have h : |diffAtomMirror| ≤ 10.7 := by
    rw [abs_le]; constructor <;> linarith [b.1, b.2]
  rw [div_lt_iff₀ (by norm_num)]
  linarith

end

end WikiPhysics.Gravimeter
