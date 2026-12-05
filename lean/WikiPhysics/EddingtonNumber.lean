import WikiPhysics.Basic

/-!
# Eddington number

Checks for the Hebrew article "מספר אדינגטון":

* the 80-digit number of the 1938 Tarner lectures is exactly `136 · 2²⁵⁶`;
* it lies between `1.574·10⁷⁹` and `1.575·10⁷⁹`, and its square root is about `3.97·10³⁹`
  (Dirac's "large number");
* `136 = 16·17/2` (independent entries of a symmetric 16×16 matrix), `137 = 136 + 1`;
* the Beck–Bethe–Riezler parody: `-(2·137 - 1) = -273`;
* a modern count: `Ω_b h² ρ_c/h² · (4/3)π R³ / m_p` with `R = 46.5` Gly lies between
  `8·10⁷⁹` and `10⁸⁰`.
-/

namespace WikiPhysics.EddingtonNumber

open WikiPhysics

/-- The number Eddington wrote out in 1938. -/
def NEdd : ℕ := 15747724136275002577605653961181555468044717914527116709366231425076185631031296

theorem NEdd_eq : NEdd = 136 * 2 ^ 256 := by
  unfold NEdd; norm_num

/-- It has 80 digits: `10⁷⁹ ≤ N < 10⁸⁰`. -/
theorem NEdd_digits : 10 ^ 79 ≤ NEdd ∧ NEdd < 10 ^ 80 := by
  unfold NEdd; constructor <;> norm_num

/-- `1.574·10⁷⁹ < N < 1.575·10⁷⁹`. -/
theorem NEdd_approx : 1574 * 10 ^ 76 < NEdd ∧ NEdd < 1575 * 10 ^ 76 := by
  unfold NEdd; constructor <;> norm_num

/-- `√N ≈ 3.97·10³⁹`: `(3.96·10³⁹)² < N < (3.97·10³⁹)²`. -/
theorem NEdd_sqrt : (396 * 10 ^ 37) ^ 2 < NEdd ∧ NEdd < (397 * 10 ^ 37) ^ 2 := by
  unfold NEdd; constructor <;> norm_num

/-- `136` independent entries of a symmetric `16 × 16` matrix, and `137 = 136 + 1`. -/
theorem sym_entries : 16 * 17 / 2 = 136 ∧ 136 + 1 = 137 := by
  constructor <;> norm_num

/-- Beck, Bethe and Riezler (1931): "absolute zero" `T₀ = -(2/α - 1)` with `1/α = 137`. -/
theorem parody : -(2 * (137 : ℤ) - 1) = -273 := by norm_num

/-- Modern estimate of the number of nucleons in the observable universe:
`Ω_b h² = 0.02237`, `ρ_c/h² = 1.8783·10⁻²⁶` kg/m³, `R = 46.5` Gly `= 4.40·10²⁶` m,
`m_p = 1.67262·10⁻²⁷` kg. The constant in front of `π` is between `2.85·10⁷⁹` and
`2.86·10⁷⁹`, so the count is between `8·10⁷⁹` and `10⁸⁰`. -/
theorem modern_count :
    (8e79 : ℝ) < 0.02237 * 1.8783e-26 * (4 / 3) * (4.40e26) ^ 3 / 1.67262e-27 * Real.pi ∧
      0.02237 * 1.8783e-26 * (4 / 3) * (4.40e26) ^ 3 / 1.67262e-27 * Real.pi < (1e80 : ℝ) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 0.02237 * 1.8783e-26 * (4 / 3) * (4.40e26) ^ 3 / 1.67262e-27 :=
    ⟨_, rfl⟩
  rw [← hC]
  have c1 : (2.85e79 : ℝ) < C := by rw [hC]; norm_num
  have c2 : C < (2.86e79 : ℝ) := by rw [hC]; norm_num
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have l : (2.85e79 : ℝ) * 3.14 < C * Real.pi :=
    mul_lt_mul'' c1 p1 (by norm_num) (by norm_num)
  have u : C * Real.pi < (2.86e79 : ℝ) * 3.15 :=
    mul_lt_mul'' c2 p2 (by linarith) (by linarith [Real.pi_pos])
  constructor
  · have : (8e79 : ℝ) < 2.85e79 * 3.14 := by norm_num
    linarith
  · have : (2.86e79 : ℝ) * 3.15 < 1e80 := by norm_num
    linarith

end WikiPhysics.EddingtonNumber
