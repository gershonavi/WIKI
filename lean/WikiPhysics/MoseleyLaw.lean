import WikiPhysics.Basic

/-!
# Moseley's law — חוק מוזלי

* Experimental axioms: the Kα₁ energies of copper (8048 eV) and tungsten (59318 eV), with bars of 1 % that are OURS.
  The measurements are far more precise; the bar states the accuracy expected of the simple formula.
* `copper_within_error_bar`: 3/4 · 13.6057 · 28² is inside. `tungsten_outside_error_bar`: the simple formula fails for Z = 74.
  `tungsten_relativistic_within_error_bar`: with the factor 1 + (5/16)(α(Z−1))² it is inside.
* `five_sixteenths`, `nickel`, `neighbour`, `bragg_cu`, `l_line`: worked numbers.
* `l_lines`: the L formula for Mo, Ag, W, Au against tabulated line energies (differences below 1.5 %). `k_beta`: screening 1.86 from the Cu Kβ₁ line.
* `doublet`: the Kα₁–Kα₂ splitting coefficient 13.6 α²/16, and the W prediction with screening 3.2. Line energies are tabulated values.
-/

namespace WikiPhysics.MoseleyLaw

noncomputable section

def Ry : ℝ := 13.6057
def simple (Z : ℝ) : ℝ := 3 / 4 * Ry * (Z - 1) ^ 2
def rel (Z : ℝ) : ℝ := simple Z * (1 + 5 / 16 * ((Z - 1) / 137.036) ^ 2)

/-- Measured Kα₁ energies, eV. -/
axiom Ecu : ℝ
axiom Ecu_bar : 7967 ≤ Ecu ∧ Ecu ≤ 8129
axiom Ew : ℝ
axiom Ew_bar : 58725 ≤ Ew ∧ Ew ≤ 59911

theorem copper_within_error_bar : 7967 ≤ simple 29 ∧ simple 29 ≤ 8129 ∧ |simple 29 - Ecu| ≤ 162 := by
  obtain ⟨h1, h2⟩ := Ecu_bar
  have a : (7967 : ℝ) ≤ simple 29 := by unfold simple Ry; norm_num
  have b : simple 29 ≤ (8129 : ℝ) := by unfold simple Ry; norm_num
  refine ⟨a, b, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem tungsten_outside_error_bar : simple 74 < Ew - 4000 := by
  obtain ⟨h1, _⟩ := Ew_bar
  have a : simple 74 < (54400 : ℝ) := by unfold simple Ry; norm_num
  linarith

theorem tungsten_relativistic_within_error_bar : 58725 ≤ rel 74 ∧ rel 74 ≤ 59911 := by
  unfold rel simple Ry; constructor <;> norm_num

theorem five_sixteenths : ((1 / 4 - 1 / 64) / (3 / 4) : ℚ) = 5 / 16 := by norm_num

theorem nickel : (27.0 : ℝ) ^ 2 < 7478 / 10.204 ∧ 7478 / 10.204 < (27.1 : ℝ) ^ 2 := by constructor <;> norm_num

theorem neighbour : (540 : ℝ) < simple 28 - simple 27 ∧ simple 28 - simple 27 < (541 : ℝ) := by
  unfold simple Ry; constructor <;> norm_num

theorem wavelength_cu : (1.5405 : ℝ) < 12398.4 / 8048 ∧ 12398.4 / 8048 < (1.5406 : ℝ) := by constructor <;> norm_num

theorem bragg_cu : (0.273 : ℝ) < 1.541 / (2 * 2.82) ∧ 1.541 / (2 * 2.82) < (0.274 : ℝ) := by constructor <;> norm_num

theorem l_line : (8380 : ℝ) < Ry * (1 / 4 - 1 / 9) * (74 - 7.4) ^ 2 ∧
    Ry * (1 / 4 - 1 / 9) * (74 - 7.4) ^ 2 < (8383 : ℝ) := by unfold Ry; constructor <;> norm_num

/-- The two-point fit: square roots of the iron and copper energies, and the prediction for molybdenum. -/
theorem two_point_fit : (80.02 : ℝ) ^ 2 < 6404 ∧ (6404 : ℝ) < 80.03 ^ 2 ∧ (89.71 : ℝ) ^ 2 < 8048 ∧
    (8048 : ℝ) < 89.72 ^ 2 ∧ (3.229 : ℝ) < (89.71 - 80.02) / 3 ∧ (89.71 - 80.02) / 3 < (3.231 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem l_lines : |(13.6057 * (5 / 36) * (42 - 7.4) ^ 2 : ℝ) - 2293.16| < 0.015 * 2293.16 ∧
    |(13.6057 * (5 / 36) * (47 - 7.4) ^ 2 : ℝ) - 2984.31| < 0.01 * 2984.31 ∧
    |(13.6057 * (5 / 36) * (74 - 7.4) ^ 2 : ℝ) - 8397.6| < 0.003 * 8397.6 ∧
    |(13.6057 * (5 / 36) * (79 - 7.4) ^ 2 : ℝ) - 9713.3| < 0.003 * 9713.3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem k_beta_unscreened : |(13.6057 * (8 / 9) * 28 ^ 2 : ℝ) - 9482| < 1 := by rw [abs_lt]; constructor <;> norm_num

theorem k_beta (x : ℝ) (hx : 0 < x) (h : 13.6057 * (8 / 9) * x ^ 2 = 8905.29) : 27.13 < x ∧ x < 27.15 := by
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

theorem doublet : |(13.6057 / 137.036 ^ 2 / 16 : ℝ) - 4.53e-5| < 0.01e-5 ∧ |(4.53e-5 * 25.8 ^ 4 : ℝ) - 19.95| < 0.2 ∧
    |(4.53e-5 * 70.8 ^ 4 : ℝ) - 1138| < 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end

end WikiPhysics.MoseleyLaw
