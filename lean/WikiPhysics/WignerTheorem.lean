import Mathlib

/-!
# Wigner's theorem (משפט ויגנר)

**No experimental axiom.** Wigner's theorem is a mathematical statement about symmetries of
quantum states; the article quotes no measured quantity. The file checks the concrete
two-dimensional (qubit) facts used in the article's worked examples.

* `inner_conj`, `conj_preserves_probability`: for `ℂ²` with `⟨x, y⟩ = x̄₁y₁ + x̄₂y₂`,
  complex conjugation `K` satisfies `⟨Kx, Ky⟩ = conj ⟨x, y⟩`, hence preserves every transition
  probability `|⟨x, y⟩|²`, although it is not linear.
* `phase_invisible`: multiplying a vector by a unit phase does not change `|⟨x, y⟩|²`.
* `transition_real_qubit`: for real qubit states `(cos(a/2), sin(a/2))`,
  `⟨ψ_a, ψ_b⟩² = (1 + cos(a − b))/2`, the Bloch-sphere formula.
* `zero_plus`: `|⟨0|+⟩|² = 1/2`.
* `reflection_det`: conjugation acts on the Bloch sphere as `diag(1, −1, 1)`, determinant `−1`;
  a rotation (from a unitary) has determinant `+1`.
* `time_reversal_square`: `T = −iσ_y K` is the real matrix `[[0, −1], [1, 0]]` followed by `K`,
  and `T² = −1` (checked entrywise): the source of Kramers degeneracy.
* `spin_half_two_pi`: `e^{−iπ} = −1`: a rotation by `2π` multiplies a spin-½ state by `−1`.
* **Not checked.** The proof of the theorem itself (in any dimension), Bargmann's theorem and
  the cohomology of projective representations are not formalised.
-/

namespace WikiPhysics.WignerTheorem

open Complex ComplexConjugate

noncomputable section

/-- Inner product on `ℂ²`, antilinear in the first slot. -/
def ip (x1 x2 y1 y2 : ℂ) : ℂ := conj x1 * y1 + conj x2 * y2

theorem inner_conj (x1 x2 y1 y2 : ℂ) :
    ip (conj x1) (conj x2) (conj y1) (conj y2) = conj (ip x1 x2 y1 y2) := by
  unfold ip; simp [map_add, map_mul]

theorem conj_preserves_probability (x1 x2 y1 y2 : ℂ) :
    Complex.normSq (ip (conj x1) (conj x2) (conj y1) (conj y2)) = Complex.normSq (ip x1 x2 y1 y2) := by
  rw [inner_conj, Complex.normSq_conj]

theorem phase_invisible (x1 x2 y1 y2 w : ℂ) (hw : Complex.normSq w = 1) :
    Complex.normSq (ip (w * x1) (w * x2) y1 y2) = Complex.normSq (ip x1 x2 y1 y2) := by
  have : ip (w * x1) (w * x2) y1 y2 = conj w * ip x1 x2 y1 y2 := by
    unfold ip; simp [map_mul]; ring
  rw [this, Complex.normSq_mul, Complex.normSq_conj, hw, one_mul]

/-- Real qubit states on a great circle of the Bloch sphere. -/
theorem transition_real_qubit (a b : ℝ) :
    (Real.cos (a / 2) * Real.cos (b / 2) + Real.sin (a / 2) * Real.sin (b / 2)) ^ 2
      = (1 + Real.cos (a - b)) / 2 := by
  have h1 : Real.cos (a / 2) * Real.cos (b / 2) + Real.sin (a / 2) * Real.sin (b / 2)
      = Real.cos (a / 2 - b / 2) := by rw [Real.cos_sub]
  rw [h1, Real.cos_sq]
  congr 2
  ring_nf

theorem zero_plus : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Determinant of `diag(1, −1, 1)`. -/
theorem reflection_det : (1 : ℝ) * (-1) * 1 = -1 := by norm_num

/-- `T = M K` with `M = [[0, −1], [1, 0]]` real, so `T² = M M̄ = M²`. Entries of `M²`. -/
theorem time_reversal_square :
    let m00 : ℝ := 0; let m01 : ℝ := -1; let m10 : ℝ := 1; let m11 : ℝ := 0
    (m00 * m00 + m01 * m10 = -1) ∧ (m00 * m01 + m01 * m11 = 0) ∧
    (m10 * m00 + m11 * m10 = 0) ∧ (m10 * m01 + m11 * m11 = -1) := by
  norm_num

/-- `−iσ_y = [[0, −1], [1, 0]]`: with `σ_y = [[0, −i], [i, 0]]`, `−i·(−i) = −1` and `−i·i = 1`. -/
theorem minus_i_sigma_y : (-I) * (-I) = -1 ∧ (-I) * I = 1 := by
  constructor <;> simp

/-- The square of an antilinear map is linear: `conj (conj z) = z`. -/
theorem conj_conj (z : ℂ) : conj (conj z) = z := by simp

/-- `e^{−iθ/2}` at `θ = 2π`. -/
theorem spin_half_two_pi : Complex.exp (-(↑Real.pi * I)) = -1 := by
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- ... and at `θ = 4π` it is back to `1`. -/
theorem spin_half_four_pi : Complex.exp (-(↑Real.pi * I)) * Complex.exp (-(↑Real.pi * I)) = 1 := by
  rw [spin_half_two_pi]; norm_num

end

end WikiPhysics.WignerTheorem
