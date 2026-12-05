import WikiPhysics.Basic

/-!
# קשר במוצקים — two textbook binding-energy calculations

* Ionic: the Born–Landé lattice energy of NaCl. With `U(r) = −M k/r + B/r⁸`, the equilibrium
  condition fixes `B`, and `U(r₀) = −(7/8) M k / r₀`; numerically ≈ 755 kJ/mol against the
  measured ≈ 787 kJ/mol (within 5%).
* Molecular: the Lennard-Jones fcc crystal, `E(x) = 2ε(A₁₂x² − A₆x)` with `x = (σ/r)⁶`, has the
  minimum `−ε A₆²/(2A₁₂) ≈ −8.61 ε`.
* The one-dimensional Madelung constant `2 ln 2`.
-/

namespace WikiPhysics.BondingSolids
open WikiPhysics

/-! ### Born–Landé -/

/-- At the equilibrium distance the force vanishes: `M k / r₀² − 8 B / r₀⁹ = 0`
when `B = M k r₀⁷ / 8`. -/
theorem bl_equilibrium (M k r0 : ℝ) (hr : r0 ≠ 0) :
    M * k / r0 ^ 2 - 8 * (M * k * r0 ^ 7 / 8) / r0 ^ 9 = 0 := by
  field_simp <;> ring

/-- and the energy there is `−(1 − 1/8) M k / r₀`. -/
theorem bl_energy (M k r0 : ℝ) (hr : r0 ≠ 0) :
    -(M * k / r0) + (M * k * r0 ^ 7 / 8) / r0 ^ 8 = -(M * k / r0) * (1 - 1 / 8) := by
  field_simp <;> ring

/-- NaCl: Madelung constant 1.747565, `e²/(4πε₀) = 1.439964 eV·nm`, `r₀ = 0.2814 nm`:
per ion pair between 7.82 and 7.83 eV; per mole (×96.485 kJ/mol per eV) between 754 and 756 kJ/mol. -/
theorem nacl_eV : 7.82 < 1.747565 * 1.439964 / 0.2814 * (1 - 1 / 8 : ℝ) ∧
    1.747565 * 1.439964 / 0.2814 * (1 - 1 / 8 : ℝ) < 7.83 := by
  constructor <;> norm_num

theorem nacl_kJ : 754 < 1.747565 * 1.439964 / 0.2814 * (1 - 1 / 8 : ℝ) * 96.485 ∧
    1.747565 * 1.439964 / 0.2814 * (1 - 1 / 8 : ℝ) * 96.485 < 756 := by
  constructor <;> norm_num

/-- Measured lattice energy of NaCl (Born–Haber cycle), kJ/mol. -/
axiom U_NaCl : ℝ
axiom U_NaCl_bar : (pm 787 3).mem U_NaCl

/-- The Born–Landé value is within 5% of the measurement. -/
theorem nacl_within_5_percent :
    |1.747565 * 1.439964 / 0.2814 * (1 - 1 / 8 : ℝ) * 96.485 - U_NaCl| < 0.05 * U_NaCl := by
  obtain ⟨a, b⟩ := nacl_kJ
  obtain ⟨c, d⟩ := U_NaCl_bar
  simp only [pm] at c d
  rw [abs_lt]; constructor <;> linarith

/-! ### Lennard-Jones crystal -/

/-- Completing the square: for `A₁₂ > 0`, `2(A₁₂x² − A₆x) ≥ −A₆²/(2A₁₂)`, with equality at
`x = A₆/(2A₁₂)`. -/
theorem lj_min (A12 A6 x : ℝ) (h : 0 < A12) :
    -(A6 ^ 2 / (2 * A12)) ≤ 2 * (A12 * x ^ 2 - A6 * x) := by
  have h' : A12 ≠ 0 := ne_of_gt h
  have key : 2 * (A12 * x ^ 2 - A6 * x) + A6 ^ 2 / (2 * A12) =
      (2 * A12 * x - A6) ^ 2 / (2 * A12) := by
    field_simp <;> ring
  have : 0 ≤ (2 * A12 * x - A6) ^ 2 / (2 * A12) := by positivity
  linarith

theorem lj_attained (A12 A6 : ℝ) (h : 0 < A12) :
    2 * (A12 * (A6 / (2 * A12)) ^ 2 - A6 * (A6 / (2 * A12))) = -(A6 ^ 2 / (2 * A12)) := by
  have h' : A12 ≠ 0 := ne_of_gt h
  field_simp <;> ring

/-- fcc lattice sums `A₁₂ = 12.13188`, `A₆ = 14.45392`: the minimum is about `−8.61 ε`, and
`(r₀/σ)⁶ = 2A₁₂/A₆ ≈ 1.679`, i.e. `r₀ ≈ 1.09 σ`. -/
theorem lj_fcc : 8.60 < (14.45392 : ℝ) ^ 2 / (2 * 12.13188) ∧ (14.45392 : ℝ) ^ 2 / (2 * 12.13188) < 8.62 ∧
    (1.090 : ℝ) ^ 6 < 2 * 12.13188 / 14.45392 ∧ 2 * 12.13188 / 14.45392 < (1.091 : ℝ) ^ 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Argon, `ε = 0.0104 eV`: 8.61 ε ≈ 0.0895 eV per atom, about 12% above the measured 0.080 eV
(the classical calculation ignores the zero-point motion of the atoms). -/
theorem argon : 0.0894 < (8.61 : ℝ) * 0.0104 ∧ (8.61 : ℝ) * 0.0104 < 0.0896 ∧
    1.11 < (8.61 * 0.0104 : ℝ) / 0.080 ∧ (8.61 * 0.0104 : ℝ) / 0.080 < 1.13 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### One-dimensional Madelung constant -/

/-- A chain of alternating charges at spacing `r`: `M = 2(1 − 1/2 + 1/3 − …) = 2 ln 2 ≈ 1.386`. -/
theorem madelung_1d : 1.3862 < 2 * Real.log 2 ∧ 2 * Real.log 2 < 1.3863 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor <;> linarith

end WikiPhysics.BondingSolids
