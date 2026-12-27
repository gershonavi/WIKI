import WikiPhysics.Basic

/-!
# Majorana spinor — ספינור מיורנה

The matrices γ^μ = iΓ^μ with Γ^μ real integer matrices:
* `G0_sq`, `Gj_sq`, `anticomm`: (Γ⁰)² = −1, (Γʲ)² = 1, and distinct Γ's anticommute, i.e. the Clifford algebra of γ^μ;
* `rest_solution`: ψ(t) = (cos mt, 0, 0, −sin mt) solves ψ' = m Γ⁰ψ component by component; `norm_const`;
* `phase_real`: a unit phase x + iy keeps a nonzero real number real only if y = 0, x = ±1;
* `seesaw_roots`, `seesaw_product`, `seesaw_small`, `seesaw_example`: eigenvalues of the mass matrix;
* `heavy_scale`: m_D = 100 GeV and m_ν = 0.05 eV need M = 2·10¹⁴ GeV.

**No experimental axiom**: the oscillation mass splitting enters only as an input to an estimate, and no Majorana particle has been
observed. **Not checked:** the classification by dimension, vanishing of the current for anticommuting fields, and Lorentz invariance.
-/

namespace WikiPhysics.MajoranaSpinor

def G0 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]
def G1 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
def G2 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def G3 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]

theorem G0_sq : G0 * G0 = -1 := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [G0, Matrix.mul_apply, Fin.sum_univ_four])

theorem Gj_sq : G1 * G1 = 1 ∧ G2 * G2 = 1 ∧ G3 * G3 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [G1, G2, G3, Matrix.mul_apply, Fin.sum_univ_four])

theorem anticomm : G0 * G1 = -(G1 * G0) ∧ G0 * G2 = -(G2 * G0) ∧ G0 * G3 = -(G3 * G0) ∧
    G1 * G2 = -(G2 * G1) ∧ G1 * G3 = -(G3 * G1) ∧ G2 * G3 = -(G3 * G2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [G0, G1, G2, G3, Matrix.mul_apply, Fin.sum_univ_four])

noncomputable section

/-- Row 1 of Γ⁰ψ is ψ₄ and row 4 is −ψ₁. -/
theorem rest_solution (m t : ℝ) :
    HasDerivAt (fun s => Real.cos (m * s)) (m * (-Real.sin (m * t))) t ∧
    HasDerivAt (fun s => -Real.sin (m * s)) (m * (-Real.cos (m * t))) t := by
  have l : HasDerivAt (fun s : ℝ => m * s) m t := by simpa using (hasDerivAt_id t).const_mul m
  constructor
  · refine l.cos.congr_deriv ?_
    ring
  · refine l.sin.neg.congr_deriv ?_
    ring

theorem norm_const (m t : ℝ) : Real.cos (m * t) ^ 2 + (-Real.sin (m * t)) ^ 2 = 1 := by
  have := Real.sin_sq_add_cos_sq (m * t); linarith [neg_sq (Real.sin (m * t))]

/-- (x + iy)·r has imaginary part y r. -/
theorem phase_real (x y r : ℝ) (hr : r ≠ 0) (hu : x ^ 2 + y ^ 2 = 1) (him : y * r = 0) : y = 0 ∧ (x = 1 ∨ x = -1) := by
  have hy : y = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact h
    · exact absurd h hr
  refine ⟨hy, ?_⟩
  have e : (x - 1) * (x + 1) = 0 := by rw [hy] at hu; linear_combination hu
  rcases mul_eq_zero.mp e with h | h
  · left; linarith
  · right; linarith

def lp (M d : ℝ) : ℝ := (M + √(M ^ 2 + 4 * d ^ 2)) / 2
def lm (M d : ℝ) : ℝ := (M - √(M ^ 2 + 4 * d ^ 2)) / 2

theorem seesaw_product (M d : ℝ) : lp M d * lm M d = -d ^ 2 ∧ lp M d + lm M d = M := by
  have h : √(M ^ 2 + 4 * d ^ 2) ^ 2 = M ^ 2 + 4 * d ^ 2 := Real.sq_sqrt (by positivity)
  unfold lp lm
  constructor
  · linear_combination (-1 / 4 : ℝ) * h
  · ring

theorem seesaw_roots (M d : ℝ) : lm M d ^ 2 - M * lm M d - d ^ 2 = 0 := by
  have h := seesaw_product M d
  have e : lp M d = M - lm M d := by linarith [h.2]
  have p := h.1
  rw [e] at p
  linear_combination -p

/-- The light eigenvalue is at most d²/M in size. -/
theorem seesaw_small (M d : ℝ) (hM : 0 < M) : -lm M d ≤ d ^ 2 / M := by
  have h := seesaw_product M d
  have s : M ≤ √(M ^ 2 + 4 * d ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg d])
  have h1 : M ≤ lp M d := by unfold lp; linarith
  have h2 : 0 ≤ -lm M d := by unfold lm; linarith
  rw [le_div_iff₀ hM]
  nlinarith [h.1]

theorem seesaw_example : 0.098 < -lm 10 1 ∧ -lm 10 1 < 0.0991 := by
  have a : (10.198 : ℝ) < √((10 : ℝ) ^ 2 + 4 * 1 ^ 2) := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have b : √((10 : ℝ) ^ 2 + 4 * 1 ^ 2) < 10.1981 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold lm
  constructor <;> linarith

theorem heavy_scale : (100 ^ 2 / (0.05 * 1e-9) : ℝ) = 2e14 := by norm_num

end

end WikiPhysics.MajoranaSpinor
