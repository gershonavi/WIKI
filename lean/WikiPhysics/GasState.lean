import WikiPhysics.Basic

/-!
# Gas — גז

* Experimental axiom: the speed of sound in dry air at 0 °C, 331.4 m/s with a bar of 0.5 m/s that is OURS.
  `sound_within_error_bar`: √(γRT/M) lies inside.
* `kinetic_energy`: pV = N m v²/3 and pV = N k T give m v²/2 = 3kT/2.
* `number_density`, `nitrogen_speed`, `pressure_check`, `molar_volume`, `free_path`, `pump`, `vdw`, `tyre`: worked numbers.
-/

namespace WikiPhysics.GasState

noncomputable section

theorem kinetic_energy (N m v2 k T : ℝ) (hN : N ≠ 0) (h : N * m * v2 / 3 = N * k * T) :
    m * v2 / 2 = 3 / 2 * k * T := by
  have h1 : N * (m * v2 / 3 - k * T) = 0 := by linear_combination h
  have h2 := (mul_eq_zero.mp h1).resolve_left hN
  linear_combination (3 / 2) * h2

theorem number_density : (2.44e25 : ℝ) < 101325 / (kB * 300) ∧ 101325 / (kB * 300) < (2.45e25 : ℝ) := by
  unfold kB; constructor <;> norm_num

theorem nitrogen_speed : (516 : ℝ) ^ 2 < 3 * R * 300 / 0.02801 ∧ 3 * R * 300 / 0.02801 < (518 : ℝ) ^ 2 := by
  unfold R kB NA; constructor <;> norm_num

theorem pressure_check : (1.01e5 : ℝ) < 1 / 3 * 1.138 * 517 ^ 2 ∧ 1 / 3 * 1.138 * 517 ^ 2 < (1.02e5 : ℝ) := by
  constructor <;> norm_num

theorem molar_volume : (0.02241 : ℝ) < R * 273.15 / 101325 ∧ R * 273.15 / 101325 < (0.02242 : ℝ) := by
  unfold R kB NA; constructor <;> norm_num

theorem free_path : (6.6e-8 : ℝ) < 1 / (1.41421 * 3.14159 * (3.7e-10) ^ 2 * 2.45e25) ∧
    1 / (1.41421 * 3.14159 * (3.7e-10) ^ 2 * 2.45e25) < (6.8e-8 : ℝ) := by constructor <;> norm_num

/-- 4^{0.4}: the number x with x⁵ = 16 lies between 1.741 and 1.742. -/
theorem pump : (1.741 : ℝ) ^ 5 < 16 ∧ (16 : ℝ) < 1.742 ^ 5 ∧ (510 : ℝ) < 293 * 1.741 ∧ (293 * 1.742 : ℝ) < 511 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem vdw : (3.99e6 : ℝ) < R * 300 / (5e-4 - 4.27e-5) - 0.364 / (5e-4) ^ 2 ∧
    R * 300 / (5e-4 - 4.27e-5) - 0.364 / (5e-4) ^ 2 < (4.01e6 : ℝ) := by
  unfold R kB NA; constructor <;> norm_num

theorem tyre : (352 : ℝ) < 320 * (323.15 / 293.15) ∧ 320 * (323.15 / 293.15) < (353 : ℝ) := by
  constructor <;> norm_num

/-- Measured speed of sound in dry air at 0 °C, m/s. -/
axiom cAir : ℝ
/-- 331.4 ± 0.5 m/s (our bar). -/
axiom cAir_bar : 330.9 ≤ cAir ∧ cAir ≤ 331.9

def cTheory : ℝ := Real.sqrt (1.4 * R * 273.15 / 0.028965)

theorem sound_within_error_bar : 330.9 ≤ cTheory ∧ cTheory ≤ 331.9 ∧ |cTheory - cAir| ≤ 1 := by
  obtain ⟨h1, h2⟩ := cAir_bar
  have a : (330.9 : ℝ) ≤ cTheory := by
    unfold cTheory; apply Real.le_sqrt_of_sq_le; unfold R kB NA; norm_num
  have b : cTheory ≤ (331.9 : ℝ) := by
    unfold cTheory; rw [Real.sqrt_le_left (by norm_num)]; unfold R kB NA; norm_num
  refine ⟨a, b, ?_⟩
  rw [abs_le]; constructor <;> linarith

end

end WikiPhysics.GasState
