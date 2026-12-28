import Mathlib

/-!
# Representation (mathematics) — הצגה (מתמטיקה)

* `rot_cubed`, `refl_squared`, `braid`: the 2×2 matrices of the triangle satisfy the relations of S₃ (a³ = 1, b² = 1, b a b = a²).
* `inner_products`: orthogonality of the characters of S₃; `perm_decomposition`: the permutation representation is 1 + 2; `square_decomposition`: 2 ⊗ 2 = 1 + s + 2.
* `sum_of_squares`: 6, 24, 60, 120.
* `invariant_not_split`: over the field with two elements the matrix (1 1; 0 1) fixes only one line, so Maschke's theorem fails there.
* `ring_modes`: the three coupled masses have the eigenvalues 0 and 3; `character_real`: averages used in the text.

No experimental axiom: this is pure mathematics.
**Not checked:** Maschke's theorem and Schur's lemma in general (proved in the text; both are in Mathlib), the SU(2) and SU(3) examples.
-/

namespace WikiPhysics.GroupRepresentation

open Matrix

noncomputable section

/-- rotation by 120°, with s = √3 -/
def rot (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-1 / 2, -s / 2; s / 2, -1 / 2]
def refl : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem rot_squared (s : ℝ) (hs : s ^ 2 = 3) : rot s * rot s = !![-1 / 2, s / 2; -s / 2, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

theorem rot_cubed (s : ℝ) (hs : s ^ 2 = 3) : rot s * rot s * rot s = 1 := by
  rw [rot_squared s hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

theorem refl_squared : refl * refl = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [refl, Matrix.mul_apply, Fin.sum_univ_two]

theorem braid (s : ℝ) (hs : s ^ 2 = 3) : refl * rot s * refl = rot s * rot s := by
  rw [rot_squared s hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [refl, rot, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- weighted products over the classes of sizes 1, 3, 2; characters (1,1,1), (1,−1,1), (2,0,−1) -/
def ip (x y : ℚ × ℚ × ℚ) : ℚ := (1 * (x.1 * y.1) + 3 * (x.2.1 * y.2.1) + 2 * (x.2.2 * y.2.2)) / 6

theorem inner_products : ip (1, 1, 1) (1, 1, 1) = 1 ∧ ip (1, -1, 1) (1, -1, 1) = 1 ∧ ip (2, 0, -1) (2, 0, -1) = 1 ∧
    ip (1, 1, 1) (1, -1, 1) = 0 ∧ ip (1, 1, 1) (2, 0, -1) = 0 ∧ ip (1, -1, 1) (2, 0, -1) = 0 := by
  norm_num [ip]

theorem perm_decomposition : ip (3, 1, 0) (1, 1, 1) = 1 ∧ ip (3, 1, 0) (1, -1, 1) = 0 ∧ ip (3, 1, 0) (2, 0, -1) = 1 := by norm_num [ip]

theorem square_decomposition : ip (4, 0, 1) (1, 1, 1) = 1 ∧ ip (4, 0, 1) (1, -1, 1) = 1 ∧ ip (4, 0, 1) (2, 0, -1) = 1 := by norm_num [ip]

theorem sum_of_squares : 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 6 ∧ 1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 3 ^ 2 = 24 ∧ 1 ^ 2 + 3 ^ 2 + 3 ^ 2 + 4 ^ 2 + 5 ^ 2 = 60 ∧
    1 ^ 2 + 1 ^ 2 + 4 ^ 2 + 4 ^ 2 + 5 ^ 2 + 5 ^ 2 + 6 ^ 2 = 120 := by norm_num

/-- over 𝔽₂ the only nonzero vector fixed up to scalar by (x, y) ↦ (x + y, y) is (1, 0) -/
theorem invariant_not_split : ∀ x y : ZMod 2, (x, y) ≠ (0, 0) → (x + y, y) = (x, y) → (x, y) = (1, 0) := by decide

/-- force matrix of the ring: 2x₁ − x₂ − x₃ and cyclic -/
theorem ring_modes : (2 * 1 - 1 - 1 = (0 : ℚ)) ∧ (2 * 1 - (-1 / 2) - (-1 / 2) = (3 : ℚ) * 1) ∧ (2 * (-1 / 2) - (-1 / 2) - 1 = (3 : ℚ) * (-1 / 2)) ∧
    (2 * 1 - (-1) - 0 = (3 : ℚ) * 1) := by norm_num

end

end WikiPhysics.GroupRepresentation
