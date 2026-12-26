import WikiPhysics.Basic

/-!
# Dirac spinor (ספינור דיראק)

Checks of the worked examples of the article (natural units, metric `(+,−,−,−)`,
Dirac representation).

* **Clifford algebra** for the real gamma matrices: `(γ⁰)² = 1`, `(γ¹)² = −1`,
  `γ⁰γ¹ + γ¹γ⁰ = 0`, `(γ³)² = −1`, `γ⁰γ³ + γ³γ⁰ = 0` (4×4 integer matrices).
* **Plane-wave spinor** with `m = 1`, `p = (0, 0, 3/4)`, `E = 5/4`, spin up:
  `u = (3/2, 0, 1/2, 0)` solves `(γ⁰E − γ³p − m)u = 0` (all four rows), `E² − p² = m²`,
  `ūu = 2m` and `u†u = 2E`.
* **Boost from rest**: `cosh η = 2cosh²(η/2) − 1` and `sinh η = 2 sinh(η/2) cosh(η/2)`, so
  `E + m = 2m cosh²(η/2)` and `p/√(E+m)` equals `√(2m) sinh(η/2)` in squared form
  `p² = 2m sinh²(η/2) · (E + m)` (symbolic).
* **Rotation by 2π**: the spinor phase `e^{−iπ} = −1`.

**Experimental axiom**: the neutron-interferometer measurement of the spin-precession angle
needed to reverse the sign of the spinor wavefunction (Rauch et al., 1978),
`716.8° ± 3.8°` (value and bar as quoted from memory). The spinor prediction `720°` lies
inside (`fourpi_within_error_bar`), and the vector-like value `360°` lies outside.
-/

namespace WikiPhysics.DiracSpinor

open Matrix

def g0 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
def g1 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def g3 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

theorem g0_sq : g0 * g0 = 1 := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [g0, Matrix.mul_apply, Fin.sum_univ_four])
theorem g1_sq : g1 * g1 = -1 := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [g1, Matrix.mul_apply, Fin.sum_univ_four])
theorem g3_sq : g3 * g3 = -1 := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [g3, Matrix.mul_apply, Fin.sum_univ_four])
theorem g01_anti : g0 * g1 + g1 * g0 = 0 := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [g0, g1, Matrix.mul_apply, Fin.sum_univ_four])
theorem g03_anti : g0 * g3 + g3 * g0 = 0 := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [g0, g3, Matrix.mul_apply, Fin.sum_univ_four])

/-- Rows of `(γ⁰E − γ³p − m)u` for `u = (3/2, 0, 1/2, 0)`, `E = 5/4`, `p = 3/4`, `m = 1`. -/
theorem dirac_rows :
    (5 / 4 : ℚ) * (3 / 2) - (3 / 4) * (1 / 2) - 1 * (3 / 2) = 0 ∧
    (5 / 4 : ℚ) * 0 - (3 / 4) * (-0) - 1 * 0 = 0 ∧
    -(5 / 4 : ℚ) * (1 / 2) - (3 / 4) * (-(3 / 2)) - 1 * (1 / 2) = 0 ∧
    -(5 / 4 : ℚ) * 0 - (3 / 4) * 0 - 1 * 0 = 0 := by
  norm_num

theorem mass_shell : (5 / 4 : ℚ) ^ 2 - (3 / 4) ^ 2 = 1 := by norm_num

theorem normalization : (3 / 2 : ℚ) ^ 2 - (1 / 2) ^ 2 = 2 * 1 ∧ (3 / 2 : ℚ) ^ 2 + (1 / 2) ^ 2 = 2 * (5 / 4) := by
  norm_num

theorem upper_lower : Real.sqrt (5 / 4 + 1) = 3 / 2 ∧ (3 / 4 : ℝ) / (3 / 2) = 1 / 2 := by
  constructor
  · rw [show (5 / 4 + 1 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · norm_num

theorem boost_energy (m η : ℝ) : m * Real.cosh η + m = 2 * m * Real.cosh (η / 2) ^ 2 := by
  have h := Real.cosh_two_mul (η / 2)
  have h2 := Real.cosh_sq (η / 2)
  rw [show 2 * (η / 2) = η by ring] at h
  rw [h]; linear_combination (-m) * h2

theorem boost_momentum (m η : ℝ) :
    (m * Real.sinh η) ^ 2 = 2 * m * Real.sinh (η / 2) ^ 2 * (m * Real.cosh η + m) := by
  have hs := Real.sinh_two_mul (η / 2)
  rw [show 2 * (η / 2) = η by ring] at hs
  rw [boost_energy, hs]; ring

theorem rotation_two_pi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

axiom precessionAngle : ℝ
/-- `716.8 ± 3.8` degrees. -/
axiom precessionAngle_bar : (WikiPhysics.pm 716.8 3.8).mem precessionAngle

theorem fourpi_within_error_bar : (WikiPhysics.pm 716.8 3.8).mem 720 := by
  unfold WikiPhysics.pm WikiPhysics.Bar.mem; constructor <;> norm_num

theorem twopi_outside_error_bar : ¬ (WikiPhysics.pm 716.8 3.8).mem 360 := by
  unfold WikiPhysics.pm WikiPhysics.Bar.mem; norm_num

end WikiPhysics.DiracSpinor
