import WikiPhysics.Basic

/-!
# Lie superalgebra

Checks for the Hebrew article "סופר-אלגברת לי":

* gl(1|1): for homogeneous 2×2 supermatrices (even = diagonal, odd = off-diagonal) the supertrace
  `str M = M₀₀ − M₁₁` of the supercommutator vanishes in all three parity cases (commutator for
  even–even and even–odd, anticommutator for odd–odd);
* the odd–odd supercommutator is symmetric: `XY + YX = YX + XY`;
* supersymmetric quantum mechanics: for odd `Q` with `{Q, Q} = 2H` and `[H, Q] = 0`, the super-Jacobi
  identity `[Q,[Q,Q]] = 0` holds, and `H = Q²` gives `⟨H⟩ = |Qψ|² ≥ 0`;
* dimensions: F(4) has even part sl(2) ⊕ so(7) of dimension 3 + 21 = 24; G(3): 3 + 14 = 17;
  osp(m|2n) has even dimension m(m−1)/2 + n(2n+1) and odd dimension 2mn (osp(1|2): 3|2, osp(4|2): 9|8);
* D(2,1;α): the maps `α ↦ 1/α` and `α ↦ −1−α` generate a group of order 6 — their composite
  `h(α) = −1/(1+α)` satisfies `h(h(h(α))) = α`.
-/

namespace WikiPhysics.LieSuperalgebra

def str (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 0 - M 1 1

def ev (a d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, d]
def od (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, b; c, 0]

theorem str_even_even (a d a' d' : ℝ) : str (ev a d * ev a' d' - ev a' d' * ev a d) = 0 := by
  simp [str, ev, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem str_even_odd (a d b c : ℝ) : str (ev a d * od b c - od b c * ev a d) = 0 := by
  simp [str, ev, od, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem str_odd_odd (b c b' c' : ℝ) : str (od b c * od b' c' + od b' c' * od b c) = 0 := by
  simp [str, od, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The odd–odd anticommutator lands in the even (diagonal) part. -/
theorem odd_odd_even (b c b' c' : ℝ) :
    od b c * od b' c' + od b' c' * od b c = ev (b * c' + b' * c) (c * b' + c' * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [od, ev, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- SUSY QM: with `Q` odd, `{Q,Q} = 2Q² = 2H` and `[Q, H] = QQ² − Q²Q = 0`, so `[Q,[Q,Q]] = 0`. -/
theorem susy_jacobi {R : Type*} [Ring R] (Q : R) : Q * (2 * (Q * Q)) - (2 * (Q * Q)) * Q = 0 := by
  noncomm_ring

theorem susy_positive (qψ : ℝ) : 0 ≤ qψ ^ 2 := sq_nonneg _

theorem F4_even : 3 + 7 * 6 / 2 = 24 := by norm_num
theorem G3_even : 3 + 14 = 17 := by norm_num

def ospEven (m n : ℕ) : ℕ := m * (m - 1) / 2 + n * (2 * n + 1)
def ospOdd (m n : ℕ) : ℕ := 2 * m * n

theorem osp12 : ospEven 1 1 = 3 ∧ ospOdd 1 1 = 2 := by decide
theorem osp42 : ospEven 4 1 = 9 ∧ ospOdd 4 1 = 8 := by decide

noncomputable def hmap (α : ℝ) : ℝ := -1 / (1 + α)

theorem D21_order_three (α : ℝ) (h0 : α ≠ 0) (h1 : 1 + α ≠ 0) : hmap (hmap (hmap α)) = α := by
  unfold hmap
  have e1 : 1 + -1 / (1 + α) = α / (1 + α) := by field_simp <;> ring
  have e1' : 1 + -1 / (1 + α) ≠ 0 := by rw [e1]; exact div_ne_zero h0 h1
  have e2 : 1 + -1 / (1 + -1 / (1 + α)) = -1 / α := by
    rw [e1]; field_simp <;> ring
  rw [e2]
  field_simp

end WikiPhysics.LieSuperalgebra
