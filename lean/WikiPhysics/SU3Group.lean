import WikiPhysics.Basic

/-!
# SU(3)

The Gell-Mann matrices are written with real integer matrices: λ₂ = i·A2, λ₅ = i·A5, λ₇ = i·A7 and λ₈ = D8/√3.
* `comm12`: [λ₁, λ₂] = 2i λ₃; `comm45`: [λ₄, λ₅] = 2i·diag(1, 0, −1); `diag_split`: the same diagonal is ½λ₃ + (√3/2)λ₈;
* `casimir_three`: 3·Σ λ_a² = 16·1, i.e. C(3) = 16/3/4 = 4/3; `traces`: normalisation;
* `dim_formula`, `casimir_formula`: the table of dimensions and Casimir values; `products`: 9 = 8 + 1, 27 = 10 + 8 + 8 + 1;
* `colour_factors`: −4/3, 1/6, −2/3, 1/3;
* `gmo_excluded_as_exact`, `gmo_within_one_percent`: the first-order mass formula misses the measured Λ mass
  (1115.683 ± 0.006 MeV, **published** bar) by more than 8 MeV, and by less than 1 %;
* `omega_prediction`: the equal-spacing prediction is within 1 % of 1672.45 ± 0.29 MeV (**published** bar).

**Not checked:** that (p, q) labels all irreducible representations, the derivation of the dimension formula, topology, asymptotic
freedom, and confinement.
-/

namespace WikiPhysics.SU3Group

abbrev M := Matrix (Fin 3) (Fin 3) ℤ

def L1 : M := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def A2 : M := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
def L3 : M := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
def L4 : M := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
def A5 : M := !![0, 0, -1; 0, 0, 0; 1, 0, 0]
def L6 : M := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
def A7 : M := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def D8 : M := !![1, 0, 0; 0, 1, 0; 0, 0, -2]

theorem comm12 : L1 * A2 - A2 * L1 = 2 • L3 := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [L1, A2, L3, Matrix.mul_apply, Fin.sum_univ_three])

theorem comm45 : L4 * A5 - A5 * L4 = 2 • !![1, 0, 0; 0, 0, 0; 0, 0, -1] := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [L4, A5, Matrix.mul_apply, Fin.sum_univ_three])

/-- diag(1,0,−1) = ½ diag(1,−1,0) + ½ diag(1,1,−2). -/
theorem diag_split : (2 : ℤ) • (!![1, 0, 0; 0, 0, 0; 0, 0, -1] : M) = L3 + D8 := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;> simp [L3, D8])

/-- (i A)² = −A², and λ₈² = D8²/3. -/
theorem casimir_three :
    3 • (L1 * L1 - A2 * A2 + L3 * L3 + L4 * L4 - A5 * A5 + L6 * L6 - A7 * A7) + D8 * D8 = 16 • (1 : M) := by
  first | decide | (ext i j; fin_cases i <;> fin_cases j <;>
    simp [L1, A2, L3, L4, A5, L6, A7, D8, Matrix.mul_apply, Fin.sum_univ_three])

theorem traces : (L1 * L1).trace = 2 ∧ (L3 * L3).trace = 2 ∧ (D8 * D8).trace = 3 * 2 ∧ (L3 * D8).trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  first | decide | simp [L1, L3, D8, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]

def dim (p q : ℕ) : ℕ := (p + 1) * (q + 1) * (p + q + 2) / 2
def cas (p q : ℚ) : ℚ := (p ^ 2 + q ^ 2 + p * q + 3 * p + 3 * q) / 3

theorem dim_formula : dim 0 0 = 1 ∧ dim 1 0 = 3 ∧ dim 2 0 = 6 ∧ dim 1 1 = 8 ∧ dim 3 0 = 10 ∧ dim 2 2 = 27 := by decide

theorem casimir_formula : cas 1 0 = 4 / 3 ∧ cas 2 0 = 10 / 3 ∧ cas 1 1 = 3 ∧ cas 3 0 = 6 ∧ cas 2 2 = 8 := by
  unfold cas; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem products : dim 1 0 * dim 0 1 = dim 1 1 + dim 0 0 ∧
    dim 1 0 ^ 3 = dim 3 0 + dim 1 1 + dim 1 1 + dim 0 0 := by decide

def factor (c : ℚ) : ℚ := (c - 4 / 3 - 4 / 3) / 2

theorem colour_factors : factor (cas 0 0) = -4 / 3 ∧ factor (cas 1 1) = 1 / 6 ∧ factor (cas 0 1) = -2 / 3 ∧
    factor (cas 2 0) = 1 / 3 := by
  unfold factor cas; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

axiom lambda_mass : ℝ
axiom lambda_bar : 1115.677 ≤ lambda_mass ∧ lambda_mass ≤ 1115.689

axiom omega_mass : ℝ
axiom omega_bar : 1672.16 ≤ omega_mass ∧ omega_mass ≤ 1672.74

noncomputable def gmo : ℝ := (2 * (938.9 + 1318.3) - 1193.2) / 3

theorem gmo_value : 1107 < gmo ∧ gmo < 1107.1 := by unfold gmo; constructor <;> norm_num

theorem gmo_excluded_as_exact : 8 < lambda_mass - gmo := by
  have := gmo_value; have := lambda_bar; linarith [gmo_value.2, lambda_bar.1]

theorem gmo_within_one_percent : lambda_mass - gmo < 0.01 * lambda_mass := by
  linarith [gmo_value.1, lambda_bar.1, lambda_bar.2]

theorem omega_prediction : |1533.4 + (1533.4 - 1384.6) - omega_mass| < 0.01 * omega_mass := by
  have h := omega_bar
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

end WikiPhysics.SU3Group
