import Mathlib

/-!
# Amorphous solid — אמורפיות

* `constraint_threshold`: r/2 + 2r − 3 = 3 iff r = 12/5; `As2Se3`: its mean coordination is exactly 12/5;
  `silicon`: r = 4 gives 7 constraints.
* `ribbon`: d²/α = 1.8·10⁻⁴ s for 30 μm and 5·10⁻⁶ m²/s, and 800 K in that time is between 4.4 and 4.5
  million K/s; the plate of 1 mm is (1000/30)² ≈ 1111 times slower.
* `window`: strain of a 1 m pane in 2.5·10¹⁰ s with η = 10²⁰ Pa s is between 2.0·10⁻⁶ and 2.1·10⁻⁶.
* `relaxation`: 10¹²/(3·10¹⁰) is between 33 and 34 s.
* `two_level_scaling`: the substitution E = kT·x takes one factor T out: this is the algebraic step only; the
  integral π²/6 is not proved.
No experimental axiom: α, G, η and the density are entered as rounded typical values.
-/

namespace WikiPhysics.AmorphousSolid

noncomputable section

theorem constraint_threshold (r : ℝ) : r / 2 + 2 * r - 3 = 3 ↔ r = 12 / 5 := by
  constructor <;> intro h <;> linarith

theorem As2Se3 : ((2 : ℝ) * 3 + 3 * 2) / 5 = 12 / 5 := by norm_num

theorem GeSe2 : ((1 : ℝ) * 4 + 2 * 2) / 3 = 8 / 3 ∧ (12 / 5 : ℝ) < 8 / 3 := by
  constructor <;> norm_num

theorem silicon : (4 : ℝ) / 2 + 2 * 4 - 3 = 7 := by norm_num

theorem ribbon : (0.00003 : ℝ) ^ 2 / 0.000005 = 0.00018 ∧ (4400000 : ℝ) < 800 / 0.00018 ∧
    800 / 0.00018 < (4500000 : ℝ) ∧ (1111 : ℝ) < (1000 / 30) ^ 2 ∧ (1000 / 30 : ℝ) ^ 2 < 1112 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem window : (2.0e-6 : ℝ) < 2500 * 9.8 * 1 / (3 * 1e20) * 2.5e10 ∧
    2500 * 9.8 * 1 / (3 * 1e20) * 2.5e10 < (2.1e-6 : ℝ) := by
  constructor <;> norm_num

theorem relaxation : (33 : ℝ) < 1e12 / 3e10 ∧ (1e12 : ℝ) / 3e10 < 34 := by
  constructor <;> norm_num

/-- n₀·k·F(E/kT) dE with E = kT·x and dE = kT dx equals n₀k²T·F(x) dx. -/
theorem two_level_scaling (n0 k T x dx : ℝ) (F : ℝ → ℝ) (hk : k ≠ 0) (hT : T ≠ 0) :
    n0 * k * F (k * T * x / (k * T)) * (k * T * dx) = n0 * k ^ 2 * T * (F x * dx) := by
  have h : k * T * x / (k * T) = x := by
    rw [mul_comm (k * T) x, mul_div_assoc, div_self (mul_ne_zero hk hT), mul_one]
  rw [h]; ring

end

end WikiPhysics.AmorphousSolid
