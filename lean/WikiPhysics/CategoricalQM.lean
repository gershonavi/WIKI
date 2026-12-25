import WikiPhysics.Basic

/-!
# Categorical quantum mechanics (מכניקת קוונטים קטגורית)

**No experimental axiom**: categorical quantum mechanics is a mathematical framework.
We check, in components for qubits (`Fin 2`), the diagrammatic equations used in the
article:
* `snake`: the cup `η = |00⟩ + |11⟩` and cap `ε = ⟨00| + ⟨11|` satisfy the yanking
  equation `(ε ⊗ 1)(1 ⊗ η) = 1`, i.e. `Σⱼ ε(i,j) η(j,k) = δᵢₖ`;
* `teleport_identity`, `teleport_x`: projecting the first two qubits of `ψ ⊗ η` on the
  Bell effect `ε` returns `ψ` on the third qubit; on the effect `ε_X(x,y) = [x = 1 − y]`
  it returns `Xψ` (so the correction is `X`);
* `frobenius`: for the copying spider (`δ: |i⟩ ↦ |ii⟩`, `μ = δ†`),
  `(1 ⊗ μ)(δ ⊗ 1) = δ ∘ μ`, both equal to the 2-in-2-out spider `[a=b=c=d]`;
* `no_copy_plus`: `δ` does not copy `|+⟩`: the `|01⟩` component of `δ|+⟩` is 0, of
  `|+⟩⊗|+⟩` it is 1/2;
* `spider_phase_fusion`: Z-phases add, `e^{iα} e^{iβ} = e^{i(α+β)}`;
* `hadamard_sq`: `H² = 1` for `H = (1/√2)[[1,1],[1,−1]]`.
-/

namespace WikiPhysics.CategoricalQM

/-- Kronecker delta on `Fin 2` as a real number. -/
def d (i j : Fin 2) : ℝ := if i = j then 1 else 0

theorem snake (i k : Fin 2) : (∑ j : Fin 2, d i j * d j k) = d i k := by
  fin_cases i <;> fin_cases k <;> simp [d, Fin.sum_univ_two]

theorem teleport_identity (ψ : Fin 2 → ℝ) (z : Fin 2) :
    (∑ x : Fin 2, ∑ y : Fin 2, d x y * ψ x * d y z) = ψ z := by
  fin_cases z <;> simp [d, Fin.sum_univ_two]

/-- Bell effect with an X: `ε_X(x,y) = [x = 1 − y]`. -/
def dX (x y : Fin 2) : ℝ := if x = 1 - y then 1 else 0

theorem teleport_x (ψ : Fin 2 → ℝ) (z : Fin 2) :
    (∑ x : Fin 2, ∑ y : Fin 2, dX x y * ψ x * d y z) = ψ (1 - z) := by
  fin_cases z <;> simp [dX, d, Fin.sum_univ_two] <;> decide

/-- Spider with one input and two outputs, and its dagger. -/
def copy (a b c : Fin 2) : ℝ := if a = b ∧ b = c then 1 else 0

theorem frobenius (a b c e : Fin 2) :
    (∑ m : Fin 2, copy a c m * copy m b e) = (∑ m : Fin 2, copy m a b * copy m c e) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> simp [copy, Fin.sum_univ_two]

theorem no_copy_plus :
    (∑ a : Fin 2, (1 / Real.sqrt 2) * copy a 0 1) = 0 ∧
      (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
  constructor
  · simp [copy, Fin.sum_univ_two]
  · rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

theorem spider_phase_fusion (α β : ℝ) :
    Complex.exp (α * Complex.I) * Complex.exp (β * Complex.I) = Complex.exp ((α + β : ℝ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem hadamard_sq :
    (1 / Real.sqrt 2) ^ 2 * (1 * 1 + 1 * 1) = 1 ∧ (1 / Real.sqrt 2) ^ 2 * (1 * 1 + 1 * (-1)) = (0:ℝ) := by
  have h : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [h]; constructor <;> norm_num

end WikiPhysics.CategoricalQM
