import Mathlib

/-!
# Lux — לוקס

* `inverse_square`: I·Ω/(r²·Ω) = I/r².
* `bulb`: 800 lm isotropic: 63–64 cd, 15.9 lx at 2 m, 254–255 lx at 0.5 m.
* `sideways`: 1.5 m off axis under a lamp at 2 m the factor is (1/2.5²)·(2/2.5) = 0.128, about half of 1/4.
* `candela_definition`: 683 lm/W at 540 THz; `red`: 683·0.107.
* `sunlight_within_error_bar`: 1000 W/m² at a luminous efficacy of sunlight (axiom: 100 ± 10 lm/W, OUR bar) is
  between 90 000 and 110 000 lx.
* `foot_candle`, `room`, `museum`, `paper`: the remaining numbers.
-/

namespace WikiPhysics.LuxUnit

noncomputable section

theorem inverse_square (I Ω r : ℝ) (hΩ : Ω ≠ 0) : I * Ω / (r ^ 2 * Ω) = I / r ^ 2 := mul_div_mul_right I (r ^ 2) hΩ

theorem bulb :
    (63.6 : ℝ) < 800 / (4 * Real.pi) ∧ 800 / (4 * Real.pi) < 63.7 ∧
      (15.9 : ℝ) < 800 / (4 * Real.pi) / 2 ^ 2 ∧ 800 / (4 * Real.pi) / 2 ^ 2 < 15.93 ∧
      (254 : ℝ) < 800 / (4 * Real.pi) / 0.5 ^ 2 ∧ 800 / (4 * Real.pi) / 0.5 ^ 2 < 255 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h1 : (63.6 : ℝ) < 800 / (4 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have h2 : 800 / (4 * Real.pi) < (63.7 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem sideways : (2 : ℝ) ^ 2 + 1.5 ^ 2 = 2.5 ^ 2 ∧ (1 : ℝ) / 2.5 ^ 2 * (2 / 2.5) = 0.128 ∧
    (0.51 : ℝ) < 0.128 / (1 / 4) ∧ (0.128 : ℝ) / (1 / 4) < 0.52 := by norm_num

theorem candela_definition : (555.0 : ℝ) < 299792458 / 540e12 * 1e9 ∧ (299792458 : ℝ) / 540e12 * 1e9 < 555.2 := by
  norm_num

theorem red : (73 : ℝ) < 683 * 0.107 ∧ (683 : ℝ) * 0.107 < 73.1 := by norm_num

/-- luminous efficacy of direct sunlight, lm/W -/
axiom sunEfficacy : ℝ
axiom sunEfficacy_bar : |sunEfficacy - 100| ≤ 10

theorem sunlight_within_error_bar : |1000 * sunEfficacy - 100000| ≤ 10000 := by
  have h := abs_le.mp sunEfficacy_bar
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem foot_candle : (10.76 : ℝ) < 1 / 0.3048 ^ 2 ∧ (1 : ℝ) / 0.3048 ^ 2 < 10.77 := by norm_num

theorem room : (20 : ℝ) * 500 = 10000 ∧ (16600 : ℝ) < 10000 / 0.6 ∧ (10000 : ℝ) / 0.6 < 16700 := by norm_num

theorem museum : (50 : ℝ) * 3000 = 100000 * 1.5 := by norm_num

theorem paper : (127 : ℝ) < 0.8 * 500 / Real.pi ∧ 0.8 * 500 / Real.pi < 128 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; nlinarith
  · rw [div_lt_iff₀ Real.pi_pos]; nlinarith

end

end WikiPhysics.LuxUnit
