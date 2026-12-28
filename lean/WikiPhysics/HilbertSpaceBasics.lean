import Mathlib

/-!
# Hilbert space — מרחב הילברט

* `cauchy_schwarz`, `parallelogram`, `pythagoras`: in any real inner product space (from Mathlib).
* `residual_orthogonal`: u − ⟨v,u⟩/‖v‖² v is orthogonal to v; `basis_distance`: ‖e − f‖² = 2 for orthonormal e, f.
* `max_norm_not_hilbert`: the maximum norm violates the parallelogram law.
* `best_line`: a = 4e − 10, b = 18 − 6e solve the two orthogonality equations; `best_line_values`.
* `parseval_basel`: 4π·S = 2π³/3 gives S = π²/6.
* `trace_commutator`: the trace of A B − B A is zero, so x p − p x = iħ is impossible for matrices.
* `real_eigenvalue`, `orthogonal_eigenvectors`: written for the numbers ⟨u, A u⟩.
* `spin_sixty`: cos²(30°) = 3/4; `angle_one_x`: (1/2)/(1/√3) = √3/2; `dimension_300`.

Pure mathematics, so there is no experimental axiom. **Not proved here:** completeness of L², the projection theorem, the Riesz representation theorem
and the spectral theorem (all of them are in Mathlib in general form).
-/

namespace WikiPhysics.HilbertSpaceBasics

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cauchy_schwarz (u v : E) : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v

theorem parallelogram (u v : E) : ‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖) :=
  parallelogram_law_with_norm ℝ u v

theorem pythagoras (u v : E) (h : inner ℝ u v = 0) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, h]; ring

theorem residual_orthogonal (u v : E) (hv : v ≠ 0) : inner ℝ v (u - (inner ℝ v u / ‖v‖ ^ 2) • v) = 0 := by
  have hn : ‖v‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.mpr hv
    positivity
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn, sub_self]

theorem basis_distance (e f : E) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (h : inner ℝ e f = 0) : ‖e - f‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real, he, hf, h]; norm_num

theorem max_norm_not_hilbert : (max (1 : ℝ) 1) ^ 2 + (max (1 : ℝ) 1) ^ 2 ≠ 2 * (max (1 : ℝ) 0) ^ 2 + 2 * (max (0 : ℝ) 1) ^ 2 := by
  norm_num

theorem best_line (e : ℝ) : (4 * e - 10) + (18 - 6 * e) / 2 = e - 1 ∧ (4 * e - 10) / 2 + (18 - 6 * e) / 3 = 1 := by
  constructor <;> ring

theorem best_line_values : (0.873 : ℝ) < 4 * Real.exp 1 - 10 ∧ 4 * Real.exp 1 - 10 < 0.874 ∧ (1.690 : ℝ) < 18 - 6 * Real.exp 1 ∧
    18 - 6 * Real.exp 1 < 1.691 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem parseval_basel (S : ℝ) (h : 4 * Real.pi * S = 2 * Real.pi ^ 3 / 3) : S = Real.pi ^ 2 / 6 := by
  have hp : (4 * Real.pi) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  rw [h]; ring

theorem trace_commutator {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : (A * B - B * A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- with s = ⟨u,u⟩ ≠ 0 and ⟨u, A u⟩ = l s = conj(l) s, the number l is its own conjugate -/
theorem real_eigenvalue (l s : ℂ) (hs : s ≠ 0) (h : l * s = (starRingEnd ℂ) l * s) : (starRingEnd ℂ) l = l :=
  (mul_right_cancel₀ hs h).symm

theorem orthogonal_eigenvectors (l m s : ℝ) (hlm : m ≠ l) (h : m * s = l * s) : s = 0 := by
  have h2 : (m - l) * s = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) hlm
  · exact h3

theorem spin_sixty : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem angle_one_x : (1 / 2) / (1 / Real.sqrt 3) = Real.cos (Real.pi / 6) := by
  rw [Real.cos_pi_div_six]
  have h : Real.sqrt 3 ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring1)

/-- 2³⁰⁰ = (2¹⁰⁰)³ -/
theorem dimension_300 : (10 : ℕ) ^ 90 < (2 ^ 100) ^ 3 ∧ ((2 : ℕ) ^ 100) ^ 3 < 10 ^ 91 := by norm_num

end

end WikiPhysics.HilbertSpaceBasics
