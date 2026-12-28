import Mathlib

/-!
# Magnetostriction — מגנטוסטריקציה

* `strain_minimum`: ½Yε² − bε ≥ −b²/(2Y), with equality at ε = b/Y.
* `along`, `across`, `volume_conserved`: values of (3/2)λ(cos²θ − 1/3) and their sum.
* `random_average`: with ⟨cos²θ⟩ = 1/3 the average strain vanishes.
* `rotation_gain`: turning M by 90° gives (3/2)λ.
* `nickel_polycrystal`, `iron_polycrystal`: (2λ₁₀₀ + 3λ₁₁₁)/5.
* `double_frequency`: cos² x = (1 + cos 2x)/2.
* `nickel_within_error_bar`: the crystal average agrees with the measured polycrystalline value.
* `stress_energy`, `tag_frequency`, `blocked_stress`: worked numbers.

Experimental axioms (parts per million): λ₁₀₀ = −46, λ₁₁₁ = −24, polycrystal −34 for nickel, from memory.
The bars (±1, ±1, ±3) are ours, reflecting the spread between handbooks; they are not published errors.
-/

namespace WikiPhysics.Magnetostriction

noncomputable section

theorem strain_minimum (Y b e : ℝ) (hY : 0 < Y) :
    -(b ^ 2 / (2 * Y)) ≤ 1 / 2 * Y * e ^ 2 - b * e := by
  have h : 1 / 2 * Y * e ^ 2 - b * e + b ^ 2 / (2 * Y) = Y / 2 * (e - b / Y) ^ 2 := by
    have := hY.ne'
    first | (field_simp; ring) | field_simp
  have n : 0 ≤ Y / 2 * (e - b / Y) ^ 2 := by positivity
  linarith

/-- strain at an angle whose cosine squared is c -/
def strain (l c : ℝ) : ℝ := 3 / 2 * l * (c - 1 / 3)

theorem along (l : ℝ) : strain l 1 = l := by unfold strain; ring

theorem across (l : ℝ) : strain l 0 = -l / 2 := by unfold strain; ring

theorem volume_conserved (l : ℝ) : strain l 1 + strain l 0 + strain l 0 = 0 := by
  unfold strain; ring

theorem random_average (l : ℝ) : strain l (1 / 3) = 0 := by unfold strain; ring

theorem rotation_gain (l : ℝ) : strain l 1 - strain l 0 = 3 / 2 * l := by unfold strain; ring

def poly (a b : ℝ) : ℝ := (2 * a + 3 * b) / 5

theorem nickel_polycrystal : poly (-46) (-24) = -32.8 := by unfold poly; norm_num

theorem iron_polycrystal : poly 21 (-21) = -4.2 := by unfold poly; norm_num

theorem double_frequency (x : ℝ) : Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
  rw [Real.cos_two_mul]; ring

axiom l100 : ℝ
axiom l100_bar : |l100 - (-46)| ≤ 1
axiom l111 : ℝ
axiom l111_bar : |l111 - (-24)| ≤ 1
axiom lpoly : ℝ
axiom lpoly_bar : |lpoly - (-34)| ≤ 3

theorem nickel_within_error_bar : |poly l100 l111 - lpoly| ≤ 5.2 := by
  have a := abs_le.mp l100_bar
  have b := abs_le.mp l111_bar
  have c := abs_le.mp lpoly_bar
  unfold poly
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- nickel shortens along its magnetisation -/
theorem nickel_shortens : poly l100 l111 < 0 ∧ lpoly < 0 := by
  have a := (abs_le.mp l100_bar).2
  have b := (abs_le.mp l111_bar).2
  have c := (abs_le.mp lpoly_bar).2
  unfold poly
  constructor <;> linarith

theorem stress_energy : (3 / 2 : ℝ) * 34e-6 * 1e8 = 5100 := by norm_num

theorem tag_frequency : (57000 : ℝ) < 4400 / (2 * 0.038) ∧ 4400 / (2 * 0.038) < (58000 : ℝ) := by
  constructor <;> norm_num

theorem blocked_stress : (3e10 : ℝ) * 1.5e-3 = 45e6 := by norm_num

end

end WikiPhysics.Magnetostriction
