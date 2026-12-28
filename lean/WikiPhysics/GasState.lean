import WikiPhysics.Basic

/-!
# Gas — גז

* Experimental axiom: the speed of sound in dry air at 0 °C, 331.4 m/s with a bar of 0.5 m/s that is OURS.
  `sound_within_error_bar`: √(γRT/M) lies inside.
* `kinetic_energy`: pV = N m v²/3 and pV = N k T give m v²/2 = 3kT/2.
* `number_density`, `nitrogen_speed`, `pressure_check`, `molar_volume`, `free_path`, `pump`, `vdw`, `tyre`: worked numbers.
* `virial_exact`: Z − 1 of van der Waals without approximation. `boyle`: the two corrections cancel at T = a/(Rb). `co2_second`: the CO₂ example.
* `lennard_jones_min`: the well depth is ε, reached at (σ/r)⁶ = 1/2. `half_box`: 16 arrangements; ln 2 bounds give the entropy 5.76 J/K.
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

theorem virial_exact (V a b RT : ℝ) (hV : V ≠ 0) (hb : V - b ≠ 0) (hR : RT ≠ 0) :
    (RT / (V - b) - a / V ^ 2) * V / RT - 1 = b / (V - b) - a / (RT * V) := by
  first | (field_simp; done) | (field_simp; ring)

theorem boyle (a b R : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hR : R ≠ 0) : b - a / (R * (a / (R * b))) = 0 := by
  have e : R * (a / (R * b)) = a / b := by first | (field_simp; done) | (field_simp; ring)
  rw [e, div_div_eq_mul_div, mul_div_cancel_left₀ _ ha, sub_self]

theorem co2_second : |(4.27e-5 - 0.364 / (8.314 * 300) : ℝ) - (-1.03e-4)| < 0.01e-4 ∧ |(0.364 / (8.314 * 4.27e-5) : ℝ) - 1025| < 1 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem lennard_jones_min (ep y : ℝ) (he : 0 < ep) : -ep ≤ 4 * ep * (y ^ 2 - y) ∧ 4 * ep * ((1 / 2 : ℝ) ^ 2 - 1 / 2) = -ep := by
  constructor
  · nlinarith [mul_nonneg he.le (sq_nonneg (y - 1 / 2))]
  · ring

theorem half_box : Nat.choose 4 0 = 1 ∧ Nat.choose 4 1 = 4 ∧ Nat.choose 4 2 = 6 ∧ 2 ^ 4 = 16 := by decide

theorem free_expansion : |8.314 * Real.log 2 - 5.76| < 0.01 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [abs_lt]; constructor <;> linarith

theorem reynolds : |(1 * 0.005 / 1.5e-5 : ℝ) - 333| < 1 ∧ (3 * 0.3 / 1.5e-5 : ℝ) = 60000 := by
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

end

end WikiPhysics.GasState
