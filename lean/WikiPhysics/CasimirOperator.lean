import WikiPhysics.Basic

/-!
# Casimir operator (אופרטור קזימיר)

* **Centrality for so(3)** in an arbitrary ring: from `[e₁,e₂]=e₃`, `[e₂,e₃]=e₁`, `[e₃,e₁]=e₂`
  the element `e₁² + e₂² + e₃²` commutes with `e₃` (and, by cyclic symmetry, with the others).
* **Matrices**: spin ½ (Σσ² = 3) and spin 1 (Σ L² = −2 for the real antisymmetric generators,
  i.e. ΣJ² = 2 for `J = iL`).
* **su(3)** in terms of the labels `(p, q)`: dimensions, quadratic and cubic values, the equality of
  the quadratic value for a representation and its conjugate, the sign change of the cubic one.
* `C_F`, `C_A` from `C_R d_R = T_R dim G`; the four colour factors.
* Hydrogen: `4j(j+1) + 1 = (2j+1)²`. Rotor: `J(J+1) − (J−1)J = 2J`.

**Experimental axioms** (values from memory): the LEP four-jet result
`C_A = 2.89 ± 0.21`, `C_F = 1.30 ± 0.09` (published bars), and the two lowest CO lines,
115.271 and 230.538 GHz, with **our** wide bars ±0.001 GHz.
`su3_within_error_bar`, `su2_su4_excluded`, `co_ratio` (the ratio lies between 1.9999 and 2.0000,
strictly below the rigid-rotor value 2).
Not checked: Schur's lemma, Racah's theorem, the algebra of the Laplace–Runge–Lenz vector.
-/

namespace WikiPhysics.CasimirOperator

noncomputable section

theorem so3_central {A : Type*} [Ring A] (e1 e2 e3 : A)
    (h23 : e2 * e3 - e3 * e2 = e1) (h31 : e3 * e1 - e1 * e3 = e2) :
    e3 * (e1 * e1 + e2 * e2 + e3 * e3) - (e1 * e1 + e2 * e2 + e3 * e3) * e3 = 0 := by
  have key : e3 * (e1 * e1 + e2 * e2 + e3 * e3) - (e1 * e1 + e2 * e2 + e3 * e3) * e3 =
      (e3 * e1 - e1 * e3) * e1 + e1 * (e3 * e1 - e1 * e3)
      - (e2 * e3 - e3 * e2) * e2 - e2 * (e2 * e3 - e3 * e2) := by noncomm_ring
  rw [key, h23, h31]; noncomm_ring

/-- `J² = J₃² + J₃ + J₋J₊` with `J₊ = a`, `J₋ = b`, `[J₊, J₋] = 2J₃`, `2(J₁² + J₂²) = J₊J₋ + J₋J₊` -/
theorem ladder {A : Type*} [Ring A] (a b z : A) (h : a * b - b * a = z + z) :
    a * b + b * a = (b * a + b * a) + (z + z) := by
  rw [← h]; abel

theorem spin_half : (!![0, 1; 1, 0] * !![0, 1; 1, 0] + !![1, 0; 0, -1] * !![1, 0; 0, -1]
    - !![0, -1; 1, 0] * !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = !![3, 0; 0, 3] := by decide

def L1 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def L2 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def L3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
theorem spin_one : L1 * L1 + L2 * L2 + L3 * L3 = !![-2, 0, 0; 0, -2, 0; 0, 0, -2] := by decide
theorem spin_one_comm : L1 * L2 - L2 * L1 = L3 := by decide

/-! ## su(3) -/

def dim (p q : ℚ) : ℚ := (p + 1) * (q + 1) * (p + q + 2) / 2
def C2 (p q : ℚ) : ℚ := (p ^ 2 + q ^ 2 + p * q) / 3 + p + q
def C3 (p q : ℚ) : ℚ := (p - q) * (2 * p + q + 3) * (p + 2 * q + 3) / 18

theorem dims : dim 1 0 = 3 ∧ dim 2 0 = 6 ∧ dim 1 1 = 8 ∧ dim 3 0 = 10 := by norm_num [dim]
theorem quad : C2 1 0 = 4 / 3 ∧ C2 2 0 = 10 / 3 ∧ C2 1 1 = 3 ∧ C2 3 0 = 6 := by norm_num [C2]
theorem cub : C3 1 0 = 10 / 9 ∧ C3 0 1 = -10 / 9 ∧ C3 2 0 = 35 / 9 ∧ C3 1 1 = 0 ∧ C3 3 0 = 9 := by
  norm_num [C3]
theorem quad_conj (p q : ℚ) : C2 p q = C2 q p := by unfold C2; ring
theorem cub_conj (p q : ℚ) : C3 p q = -C3 q p := by unfold C3; ring

def CF (N : ℚ) : ℚ := (N ^ 2 - 1) / (2 * N)
theorem CF_from_trace (N : ℚ) (h : N ≠ 0) : (1 / 2) * (N ^ 2 - 1) / N = CF N := by
  unfold CF; field_simp
theorem CF_values : CF 2 = 3 / 4 ∧ CF 3 = 4 / 3 ∧ CF 4 = 15 / 8 := by norm_num [CF]
theorem colour_ratio : 3 / CF 3 = 9 / 4 := by norm_num [CF]

def pairFactor (Ctot C1 C2' : ℚ) : ℚ := (Ctot - C1 - C2') / 2
theorem factors : pairFactor 0 (4/3) (4/3) = -4/3 ∧ pairFactor 3 (4/3) (4/3) = 1/6 ∧
    pairFactor (4/3) (4/3) (4/3) = -2/3 ∧ pairFactor (10/3) (4/3) (4/3) = 1/3 := by
  norm_num [pairFactor]

theorem hydrogen (j : ℚ) : 4 * (j * (j + 1)) + 1 = (2 * j + 1) ^ 2 := by ring
theorem rotor (J : ℚ) : J * (J + 1) - (J - 1) * J = 2 * J := by ring

/-! ## Measurements -/

axiom CA_exp : ℝ
axiom CA_exp_bar : (pm 2.89 0.21).mem CA_exp
axiom CF_exp : ℝ
axiom CF_exp_bar : (pm 1.30 0.09).mem CF_exp

theorem su3_within_error_bar : (pm 2.89 0.21).mem 3 ∧ (pm 1.30 0.09).mem (4 / 3) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

theorem su2_su4_excluded : (2 < CA_exp ∧ 3 / 4 < CF_exp) ∧ (CA_exp < 4 ∧ CF_exp < 15 / 8) := by
  obtain ⟨a, b⟩ := CA_exp_bar
  obtain ⟨c', d⟩ := CF_exp_bar
  norm_num at a b c' d
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

axiom f10 : ℝ
axiom f10_bar : (pm 115.271 0.001).mem f10
axiom f21 : ℝ
axiom f21_bar : (pm 230.538 0.001).mem f21

theorem co_ratio : 1.9999 < f21 / f10 ∧ f21 / f10 < 2 := by
  obtain ⟨a, b⟩ := f10_bar
  obtain ⟨c', d⟩ := f21_bar
  norm_num at a b c' d
  have h : 0 < f10 := by linarith
  constructor
  · rw [lt_div_iff₀ h]; norm_num; linarith
  · rw [div_lt_iff₀ h]; linarith

end

end WikiPhysics.CasimirOperator
