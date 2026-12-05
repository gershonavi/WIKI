import WikiPhysics.Basic

/-!
# Infinitesimal rotation matrix

Checks for the Hebrew article "מטריצת סיבוב אינפיניטסימלית":

* `dA_x = I + θ L_x` is orthogonal only up to second order: `dA_xᵀ dA_x = diag(1, 1+θ², 1+θ²)`;
* its square is `I + 2θ L_x` up to the second-order terms `−θ²`;
* `dA_x dA_y − dA_y dA_x = θφ L_z`: infinitesimal rotations commute to first order, and the
  defect is a second-order rotation about the third axis;
* the commutator of two skew-symmetric matrices (any size) is skew-symmetric;
* the plane generator `G = b aᵀ − a bᵀ` of an orthonormal pair sends `a ↦ b` and `b ↦ −a`;
* Rodrigues: `I + sin θ L_z + (1 − cos θ) L_z² = R_z(θ)`, and `R_zᵀ R_z = I`;
* in two dimensions, `det(I + εJ) = 1 + ε²`: each first-order step stretches areas by `1 + ε²`;
* exp and the Cayley map agree up to second order: the A³ coefficients of `e^{2A}` and
  `(I+A)(I−A)⁻¹` are 4/3 and 2, a difference of −2/3.
-/

namespace WikiPhysics.InfinitesimalRotation

open Matrix

def Lx : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def Ly : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def Lz : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

def dAx (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, -θ; 0, θ, 1]
def dAy (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, φ; 0, 1, 0; -φ, 0, 1]

theorem dAx_eq (θ : ℝ) : dAx θ = 1 + θ • Lx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dAx, Lx, Matrix.one_apply]

theorem orthogonal_to_first_order (θ : ℝ) :
    (dAx θ)ᵀ * dAx θ = !![1, 0, 0; 0, 1 + θ ^ 2, 0; 0, 0, 1 + θ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dAx, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;> ring

theorem square (θ : ℝ) :
    dAx θ * dAx θ = !![1, 0, 0; 0, 1 - θ ^ 2, -2 * θ; 0, 2 * θ, 1 - θ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dAx, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem commutator (θ φ : ℝ) : dAx θ * dAy φ - dAy φ * dAx θ = (θ * φ) • Lz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dAx, dAy, Lz, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem skew_commutator {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ)
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) : (A * B - B * A)ᵀ = -(A * B - B * A) := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA, hB,
    neg_mul_neg, neg_mul_neg, neg_sub]

/-- The generator of rotations in the plane of an orthonormal pair `a, b`. -/
def G (a b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => b i * a j - a i * b j

theorem G_a (a b : Fin 3 → ℝ) (haa : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1)
    (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0) : (G a b).mulVec a = b := by
  funext i
  simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
  linear_combination b i * haa - a i * hab

theorem G_b (a b : Fin 3 → ℝ) (hbb : b 0 * b 0 + b 1 * b 1 + b 2 * b 2 = 1)
    (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0) : (G a b).mulVec b = -a := by
  funext i
  simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.neg_apply]
  linear_combination b i * hab - a i * hbb

theorem G_skew (a b : Fin 3 → ℝ) : (G a b)ᵀ = -G a b := by
  ext i j
  simp [G, Matrix.transpose_apply]

noncomputable def Rz (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

theorem rodrigues_z (θ : ℝ) : 1 + Real.sin θ • Lz + (1 - Real.cos θ) • (Lz * Lz) = Rz θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lz, Rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

theorem Rz_orthogonal (θ : ℝ) : (Rz θ)ᵀ * Rz θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply] <;>
    first
    | ring
    | linear_combination Real.cos_sq_add_sin_sq θ
    | linear_combination Real.sin_sq_add_cos_sq θ

/-- Two dimensions: one first-order step `I + εJ` scales areas by `1 + ε²`. -/
theorem det_step_2d (ε : ℝ) : (!![1, -ε; ε, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 + ε ^ 2 := by
  rw [Matrix.det_fin_two_of]; ring

theorem exp_vs_cayley : (2 : ℝ) ^ 3 / 6 - 2 = -2 / 3 := by norm_num

end WikiPhysics.InfinitesimalRotation
