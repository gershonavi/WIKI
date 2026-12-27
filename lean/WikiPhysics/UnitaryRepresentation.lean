import Mathlib

/-!
# Unitary representation — הצגה אוניטרית

* `A_involution`, `A_not_orthogonal`, `averaged_form`, `averaged_invariant`, `averaged_orthogonal`:
  the worked example of averaging over the two-element group.
* `orthogonal_complement_invariant`: if every π(g) preserves a form and W is invariant, so is W^⊥
  (stated for an abstract group action by linear maps).
* `trace_cyclic_commutator`: tr(A[B,C]) = tr([A,B]C).
* `lorentz_trace_identity`: from [J,K₁] = iK₂ and [K₁,K₂] = −iJ it follows that tr J² = −tr K₂²;
  `lorentz_no_unitary`: if J and K₂ are Hermitian matrices, J = 0 and K₂ = 0.
* `s3_character`, `s3_dimensions`, `spin_half_square`, `parseval_z4`: the worked character computations.

No experimental axiom: this is a mathematical article.
-/

namespace WikiPhysics.UnitaryRepresentation

noncomputable section

open Matrix

def A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, -1]
def P : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1/2; 1/2, 3/2]

theorem A_involution : A * A = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]

theorem A_not_orthogonal : Aᵀ * A ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [A, Matrix.mul_apply, Fin.sum_univ_two] at this

theorem averaged_form : (1 / 2 : ℚ) • (1 + Aᵀ * A) = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, P, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem averaged_invariant : Aᵀ * P * A = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, P, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- (1,0) and (1,−2) are orthogonal for the form P -/
theorem averaged_orthogonal : (1 : ℚ) * (1 * 1 + 1 / 2 * (-2)) + 0 * (1 / 2 * 1 + 3 / 2 * (-2)) = 0 := by
  norm_num

theorem orthogonal_complement_invariant {G V : Type*} [Group G] (act : G → V → V) (f : V → V → ℂ)
    (h1 : ∀ x, act 1 x = x) (hm : ∀ g k x, act (g * k) x = act g (act k x))
    (hu : ∀ g x y, f (act g x) (act g y) = f x y)
    (W : Set V) (hW : ∀ g, ∀ w ∈ W, act g w ∈ W)
    (y : V) (hy : ∀ w ∈ W, f y w = 0) (g : G) : ∀ w ∈ W, f (act g y) w = 0 := by
  intro w hw
  have e : act g (act g⁻¹ w) = w := by rw [← hm, mul_inv_cancel, h1]
  rw [← e, hu]
  exact hy _ (hW _ _ hw)

theorem trace_cyclic_commutator {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    trace (X * (Y * Z - Z * Y)) = trace ((X * Y - Y * X) * Z) := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [Matrix.trace_mul_comm (X * Z) Y, mul_assoc]

theorem lorentz_trace_identity {n : ℕ} (J K1 K2 : Matrix (Fin n) (Fin n) ℂ)
    (h1 : J * K1 - K1 * J = Complex.I • K2) (h2 : K1 * K2 - K2 * K1 = (-Complex.I) • J) :
    trace (J * J) = -trace (K2 * K2) := by
  have t := trace_cyclic_commutator J K1 K2
  rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at t
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination Complex.I * t + (trace (J * J) + trace (K2 * K2)) * hI

theorem lorentz_no_unitary {n : ℕ} (J K1 K2 : Matrix (Fin n) (Fin n) ℂ)
    (h1 : J * K1 - K1 * J = Complex.I • K2) (h2 : K1 * K2 - K2 * K1 = (-Complex.I) • J)
    (hJ : Jᴴ = J) (hK : K2ᴴ = K2) : J = 0 ∧ K2 = 0 := by
  have key : ∀ M : Matrix (Fin n) (Fin n) ℂ, trace (Mᴴ * M) = ((∑ i, ∑ j, ‖M j i‖ ^ 2 : ℝ) : ℂ) := by
    intro M
    simp only [trace, diag_apply, mul_apply, conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Complex.conj_mul' (M j i)
  have t := lorentz_trace_identity J K1 K2 h1 h2
  have a := key J
  have b := key K2
  rw [hJ] at a
  rw [hK] at b
  rw [a, b] at t
  have t' : (∑ i, ∑ j, ‖J j i‖ ^ 2 : ℝ) = -(∑ i, ∑ j, ‖K2 j i‖ ^ 2 : ℝ) := by exact_mod_cast t
  have p1 : (0 : ℝ) ≤ ∑ i, ∑ j, ‖J j i‖ ^ 2 := by positivity
  have p2 : (0 : ℝ) ≤ ∑ i, ∑ j, ‖K2 j i‖ ^ 2 := by positivity
  have zero : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∑ i, ∑ j, ‖M j i‖ ^ 2 : ℝ) = 0 → M = 0 := by
    intro M hM
    ext j i
    have q1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖M j i‖)).mp hM i (Finset.mem_univ i)
    have q2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg ‖M j i‖)).mp q1 j (Finset.mem_univ j)
    simpa using q2
  exact ⟨zero J (by linarith), zero K2 (by linarith)⟩

theorem s3_character : (1 / 6 : ℚ) * (2 ^ 2 + 2 * (-1) ^ 2 + 3 * 0 ^ 2) = 1 := by norm_num

theorem s3_dimensions : 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 6 := by norm_num

theorem spin_half_square (t : ℝ) :
    (2 * Real.cos (t / 2)) ^ 2 = 1 + (1 + 2 * Real.cos t) := by
  have h := Real.cos_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  rw [h]; ring

theorem parseval_z4 :
    (4 : ℚ) ^ 2 + (1 ^ 2 + 1 ^ 2) + (-2) ^ 2 + (1 ^ 2 + 1 ^ 2) = 4 * (1 ^ 2 + 2 ^ 2 + 0 ^ 2 + 1 ^ 2) := by
  norm_num

end

end WikiPhysics.UnitaryRepresentation
