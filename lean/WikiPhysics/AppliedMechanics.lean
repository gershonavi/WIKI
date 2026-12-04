import WikiPhysics.Basic

/-!
# מכניקה שימושית (Applied mechanics)

Archimedes' principle from hydrostatic pressure, Archimedes' crown, the cantilever tip
deflection, and Euler buckling of a steel column.
-/

namespace WikiPhysics.AppliedMechanics
open WikiPhysics

/-- Buoyancy: a block of height `a` and horizontal area `A`, top at depth `h`. The pressure on
the bottom exceeds that on the top by `ρ g a`; the net upward force is `ρ g a A = ρ g V`. -/
theorem buoyancy (ρ g h a A : ℝ) : ρ * g * (h + a) * A - ρ * g * h * A = ρ * g * (a * A) := by
  ring

/-- Archimedes' crown: 1000 g of gold (19.3 g/cm³) displaces 51.8 cm³, 1000 g of silver
(10.5 g/cm³) 95.2 cm³, and a 70/30 gold–silver crown about 64.8 cm³ — measurably more. -/
theorem crown : 51.8 < (1000 : ℝ) / 19.3 ∧ (1000 : ℝ) / 19.3 < 51.9 ∧
    95.2 < (1000 : ℝ) / 10.5 ∧ (1000 : ℝ) / 10.5 < 95.3 ∧
    64.8 < 700 / (19.3 : ℝ) + 300 / 10.5 ∧ 700 / (19.3 : ℝ) + 300 / 10.5 < 64.9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Cantilever deflection `y(x) = P x² (3L − x) / (6 E I)`: zero at the wall, and at the tip
`y(L) = P L³ / (3 E I)`. -/
theorem cantilever_tip (P L E I : ℝ) (hE : E ≠ 0) (hI : I ≠ 0) :
    P * L ^ 2 * (3 * L - L) / (6 * E * I) = P * L ^ 3 / (3 * E * I) := by
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hE) hI)
    (mul_ne_zero (mul_ne_zero (by norm_num) hE) hI)]
  ring

theorem cantilever_wall (P L E I : ℝ) : P * 0 ^ 2 * (3 * L - 0) / (6 * E * I) = 0 := by
  simp

/-- The example in the figure: P = 1 kN, L = 2 m, E = 200 GPa, I = 8.33 × 10⁻⁶ m⁴: the tip
moves 1.6 mm. -/
theorem cantilever_example : 1.59e-3 < (1000 : ℝ) * 2 ^ 3 / (3 * 200e9 * 8.33e-6) ∧
    (1000 : ℝ) * 2 ^ 3 / (3 * 200e9 * 8.33e-6) < 1.61e-3 := by
  constructor <;> norm_num

/-- Euler buckling: steel (E = 200 GPa), 10 cm × 10 cm square section (I = b⁴/12), pinned ends,
L = 3 m: `P_cr = π² E I / L²` ≈ 1.83 MN. -/
theorem euler_column : 1.82e6 < Real.pi ^ 2 * 200e9 * (0.1 ^ 4 / 12) / 3 ^ 2 ∧
    Real.pi ^ 2 * 200e9 * (0.1 ^ 4 / 12) / 3 ^ 2 < 1.84e6 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have q1 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
  constructor <;> nlinarith

end WikiPhysics.AppliedMechanics
