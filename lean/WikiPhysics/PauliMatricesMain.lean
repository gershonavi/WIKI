import WikiPhysics.Basic

/-!
# Pauli matrices — מטריצות פאולי

* `sq_x`, `sq_y`, `sq_z`, `xy`, `yx`, `yz`, `zx`: the multiplication table. `zxy`: σz σx σy = i.
* `vector_product`: (a·σ)(b·σ) = (a·b) I + i (a×b)·σ, all four entries. `vector_square`: (a·σ)² = |a|² I.
* `trace_det`: trace 0 and determinant −|a|² of a·σ. `eigen_example`: the 2×2 example with eigenvalues 4 and −2.
* `spin_up_direction`: (cos θ/2, sin θ/2) is the +1 eigenvector for the direction θ in the xz-plane; `mean_value`.
* `rotation_of_x`: U σx U† = cos θ σx + sin θ σy; `full_turn`: cos 180° = −1.
* `two_quarter_turns`: the composition example (120° about (1,1,−1)/√3).
* `mermin_last_column`: (Z⊗Z)(X⊗X)(Y⊗Y) = −1; `mermin_first_rows`; `classical_bound`: nine values ±1 give at most 4.

**Experimental axiom** (published standard uncertainty): the Mermin square measured with two trapped ions in the singlet state,
5.46(4) (Kirchmair et al., Nature 460 (2009) 494). `classical_outside_error_bar`: the bound 4 of non-contextual models is excluded by more
than 30 standard deviations. The ideal quantum value 6 is also above the bar, because the gates are imperfect (fidelity about 97 %); this is
stated in the article and not hidden.
-/

namespace WikiPhysics.PauliMatricesMain

noncomputable section

open Matrix Complex
open scoped Kronecker

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def X : M2 := !![0, 1; 1, 0]
def Y : M2 := !![0, -I; I, 0]
def Z : M2 := !![1, 0; 0, -1]

theorem sq_x : X * X = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
theorem sq_y : Y * Y = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
theorem sq_z : Z * Z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
theorem xy : X * Y = I • Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two]
theorem yx : Y * X = -(I • Z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two]
theorem yz : Y * Z = I • X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two]
theorem zx : Z * X = I • Y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem zxy : Z * X * Y = I • (1 : M2) := by rw [zx, Matrix.smul_mul, sq_y]

/-- the four entries of (a·σ)(b·σ) = (a·b) + i (a×b)·σ, with a·σ = (a₃, a₁ − i a₂; a₁ + i a₂, −a₃) -/
theorem vector_product (a1 a2 a3 b1 b2 b3 : ℂ) :
    a3 * b3 + (a1 - I * a2) * (b1 + I * b2) = (a1 * b1 + a2 * b2 + a3 * b3) + I * (a1 * b2 - a2 * b1) ∧
    a3 * (b1 - I * b2) + (a1 - I * a2) * (-b3) = I * ((a2 * b3 - a3 * b2) - I * (a3 * b1 - a1 * b3)) ∧
    (a1 + I * a2) * b3 + (-a3) * (b1 + I * b2) = I * ((a2 * b3 - a3 * b2) + I * (a3 * b1 - a1 * b3)) ∧
    (a1 + I * a2) * (b1 - I * b2) + (-a3) * (-b3) = (a1 * b1 + a2 * b2 + a3 * b3) - I * (a1 * b2 - a2 * b1) := by
  have h : I ^ 2 = -1 := I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-(a2 * b2)) * h
  · linear_combination (a3 * b1 - a1 * b3) * h
  · linear_combination (-(a3 * b1 - a1 * b3)) * h
  · linear_combination (-(a2 * b2)) * h

theorem vector_square (a1 a2 a3 : ℂ) : a3 * a3 + (a1 - I * a2) * (a1 + I * a2) = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
  linear_combination (-(a2 ^ 2)) * I_sq

theorem trace_det (a1 a2 a3 : ℂ) : a3 + (-a3) = 0 ∧
    a3 * (-a3) - (a1 - I * a2) * (a1 + I * a2) = -(a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
  refine ⟨by ring, by linear_combination (a2 ^ 2) * I_sq⟩

/-- trace and determinant of (3, 1−2i; 1+2i, −1) are those of the eigenvalues 4 and −2 -/
theorem eigen_example : (3 : ℂ) + (-1) = 4 + (-2) ∧ (3 : ℂ) * (-1) - (1 - 2 * I) * (1 + 2 * I) = 4 * (-2) ∧
    (1 : ℝ) ^ 2 + 2 ^ 2 + 2 ^ 2 = 3 ^ 2 := by
  refine ⟨by norm_num, by linear_combination 4 * I_sq, by norm_num⟩

theorem spin_up_direction (t : ℝ) :
    Real.cos (2 * t) * Real.cos t + Real.sin (2 * t) * Real.sin t = Real.cos t ∧
    Real.sin (2 * t) * Real.cos t - Real.cos (2 * t) * Real.sin t = Real.sin t := by
  constructor
  · rw [← Real.cos_sub]; congr 1; ring
  · rw [← Real.sin_sub]; congr 1; ring

theorem mean_value (t : ℝ) : Real.cos t ^ 2 - Real.sin t ^ 2 = Real.cos (2 * t) := (Real.cos_two_mul' t).symm

/-- the entry (1,2) of U σx U† with U = diag(c − i s, c + i s) is (c − i s)² = cos θ − i sin θ -/
theorem rotation_of_x (t : ℝ) :
    ((Real.cos t : ℂ) - I * Real.sin t) ^ 2 = (Real.cos (2 * t) : ℂ) - I * Real.sin (2 * t) := by
  rw [Real.cos_two_mul', Real.sin_two_mul]
  push_cast
  linear_combination ((Complex.sin t) ^ 2) * I_sq

theorem full_turn : Real.cos (2 * Real.pi / 2) = -1 := by
  rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]

theorem expand (P Q : M2) : (1 - P) * (1 - Q) = 1 - Q - P + P * Q := by
  rw [sub_mul, one_mul, mul_sub, mul_one]; abel

theorem two_quarter_turns : (1 - I • Y) * (1 - I • X) = 1 - I • X - I • Y + I • Z := by
  have h : (I • Y) * (I • X) = I • Z := by
    rw [Matrix.smul_mul, Matrix.mul_smul, yx, smul_smul, I_mul_I]; simp
  rw [expand, h]

theorem angle_120 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three

/-! ### Mermin's square -/

theorem mermin_last_column : (Z ⊗ₖ Z) * (X ⊗ₖ X) * (Y ⊗ₖ Y) = -1 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, zxy, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, I_mul_I, Matrix.one_kronecker_one]
  simp

theorem mermin_third_row : (Z ⊗ₖ X) * (X ⊗ₖ Z) * (Y ⊗ₖ Y) = 1 := by
  have h1 : X * Z * Y = (-I) • (1 : M2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, zxy, h1, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, Matrix.one_kronecker_one]
  simp

/-- the nine values ±1, coded by 0 and 1 -/
def val : Fin 2 → ℤ := ![1, -1]

theorem classical_bound : ∀ a b c d e f g h k : Fin 2,
    val a * val b * val c + val d * val e * val f + val g * val h * val k +
    val a * val d * val g + val b * val e * val h - val c * val f * val k ≤ 4 := by decide +kernel

axiom mermin_measured : ℝ
/-- published standard uncertainty -/
axiom mermin_measured_bar : (pm 5.46 0.04).mem mermin_measured

theorem classical_outside_error_bar : ¬ (pm 5.46 0.04).mem 4 := by
  rintro ⟨a, _⟩; norm_num at a

theorem classical_excluded : 4 + 30 * 0.04 < mermin_measured := by
  obtain ⟨a, _⟩ := mermin_measured_bar
  have : (5.42 : ℝ) ≤ mermin_measured := le_trans (by norm_num) a
  linarith

end

end WikiPhysics.PauliMatricesMain
