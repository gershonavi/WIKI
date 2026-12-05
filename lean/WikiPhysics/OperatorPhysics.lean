import WikiPhysics.Basic

/-!
# Operator (physics) (אופרטור (פיזיקה))

* Exponential map: on f(x) = x², exp(−aD) stops after three terms and gives (x − a)² exactly.
* The 2×2 rotation generator J = [[0,−1],[1,0]] satisfies J² = −1, so exp(θJ) = cos θ + J sin θ.
* Real eigenvalues are not enough for an observable: M = [[1,1],[0,2]] has eigenvectors (1,0) (eigenvalue 1)
  and (1,1) (eigenvalue 2), which are not orthogonal; expanding (0,1) in the normalised eigenvectors gives
  "probabilities" 1 + 2 = 3.
* No finite matrices satisfy [A, B] = c·1 with c ≠ 0 (take the trace): the canonical commutation relation
  needs infinite dimensions.
* Particle in a box (ground state): (Δx Δp / ħ)² = π²/12 − 1/2 > 1/4, i.e. the Robertson bound holds; the
  product is below 0.6.
* Davisson–Germer (1927): 54 eV electrons; nickel spacing 0.215 nm and the 50° peak give λ = 0.165 ± 0.003 nm.
  de Broglie λ = 1.22643/√54 nm = 0.1669 nm is inside; a 54 eV photon (λ = 1239.84/54 = 22.96 nm) is excluded.
* Hydrogen 2p lifetime 1.596 ns ⇒ natural linewidth 1/(2πτ) ≈ 99.7 MHz.
-/

namespace WikiPhysics.OperatorPhysics

theorem exp_translation_square (x a : ℝ) : x ^ 2 - a * (2 * x) + a ^ 2 / 2 * 2 = (x - a) ^ 2 := by ring

def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem J_sq : J * J = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

def M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]

def v1 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
def v2 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

theorem M_eigen1 : M * v1 = v1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, v1, Matrix.mul_apply, Fin.sum_univ_two]

theorem M_eigen2 : M * v2 = (2 : ℝ) • v2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, v2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem M_not_symmetric : M ≠ M.transpose := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [M, Matrix.transpose_apply] at this

theorem eigenvectors_not_orthogonal : (1 : ℝ) * 1 + 0 * 1 ≠ 0 := by norm_num

/-- (0,1) = −(1,0) + √2·((1,1)/√2): the squared coefficients add to 3, not 1. -/
theorem fake_probabilities : (-1 : ℝ) ^ 2 + (Real.sqrt 2) ^ 2 = 3 := by
  rw [Real.sq_sqrt (by norm_num)]; norm_num

theorem no_finite_ccr (n : ℕ) (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : c ≠ 0) :
    A * B - B * A ≠ c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at ht
  rcases mul_eq_zero.1 ht.symm with h1 | h1
  · exact hc h1
  · have : n = 0 := by exact_mod_cast h1
    omega

theorem box_robertson : 1 / 4 < Real.pi ^ 2 / 12 - 1 / 2 := by
  have h := Real.pi_gt_d2
  nlinarith

theorem box_product_below_06 : Real.pi ^ 2 / 12 - 1 / 2 < (0.6 : ℝ) ^ 2 := by
  have h := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

axiom lambda_DG : ℝ
axiom lambda_DG_bar : (pm 0.165 0.003).mem lambda_DG

theorem de_broglie_within_error_bar : (pm 0.165 0.003).mem (1.22643 / Real.sqrt 54) := by
  have h1 : (7.348 : ℝ) < Real.sqrt 54 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 54 < (7.349 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < Real.sqrt 54 := by linarith
  constructor
  · show (0.165 : ℝ) - 0.003 ≤ 1.22643 / Real.sqrt 54
    rw [le_div_iff₀ hp]; nlinarith
  · show 1.22643 / Real.sqrt 54 ≤ (0.165 : ℝ) + 0.003
    rw [div_le_iff₀ hp]; nlinarith

theorem photon_excluded : ¬ (pm 0.165 0.003).mem (1239.84 / 54) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem lyman_alpha_width : 99.6e6 < 1 / (2 * Real.pi * 1.596e-9) ∧ 1 / (2 * Real.pi * 1.596e-9) < 99.8e6 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : 0 < 2 * Real.pi * 1.596e-9 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.OperatorPhysics
