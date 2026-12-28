import WikiPhysics.Basic

/-!
# Gluon — גלואון

* Measured values (axioms, published bars, LEP four-jet and event-shape analyses as quoted by the Particle Data
  Group): C_A = 2.89 ± 0.21 and C_F = 1.30 ± 0.09.
  `CA_within_error_bar`, `CF_within_error_bar`: the values derived from the colour weights, 3 and 4/3, lie inside.
  `abelian_outside_error_bar`: C_A = 0 (gluons without self-coupling) is excluded.
* `commutator`: [λ₁, λ₂] = 2i λ₃ for the Gell-Mann matrices. `count`: 3² − 1 = 8.
* `orthogonal`: the two colour-neutral octet states are orthogonal to each other and to the singlet.
* `jet_angle`: the angle formula follows from the invariant mass. `jet_example`: 1 − cos θ for x = (0.9, 0.7, 0.4).
* `b0_from_spin`: 3(4 − 1/3) = 11. `free_up_to_16`: b₀ > 0 iff n_f ≤ 16. `qgp_dof`: 37.
* Not proved: the running formula itself, the spin analysis, confinement, the parton momentum fractions.
-/

namespace WikiPhysics.GluonArticle

noncomputable section

open Matrix

/-- colour factor of the quark: 8 directions times the sum of T₃² over the triplet, shared by 3 states -/
def CF : ℝ := 8 * ((1 / 2) ^ 2 + (-1 / 2) ^ 2 + 0 ^ 2) / 3
/-- colour factor of the gluon: weights ±1, ±1/2 (twice), 0 (twice), shared by 8 states -/
def CA : ℝ := 8 * (1 ^ 2 + (-1) ^ 2 + 2 * (1 / 2) ^ 2 + 2 * (-1 / 2) ^ 2 + 2 * 0 ^ 2) / 8

axiom CAexp : ℝ
axiom CAexp_bar : (2.89 : ℝ) - 0.21 ≤ CAexp ∧ CAexp ≤ (2.89 : ℝ) + 0.21
axiom CFexp : ℝ
axiom CFexp_bar : (1.30 : ℝ) - 0.09 ≤ CFexp ∧ CFexp ≤ (1.30 : ℝ) + 0.09

theorem CF_value : CF = 4 / 3 := by unfold CF; norm_num
theorem CA_value : CA = 3 := by unfold CA; norm_num
theorem ratio : CA / CF = 9 / 4 := by rw [CF_value, CA_value]; norm_num

theorem CA_within_error_bar : (2.89 : ℝ) - 0.21 ≤ CA ∧ CA ≤ (2.89 : ℝ) + 0.21 := by
  rw [CA_value]; constructor <;> norm_num
theorem CF_within_error_bar : (1.30 : ℝ) - 0.09 ≤ CF ∧ CF ≤ (1.30 : ℝ) + 0.09 := by
  rw [CF_value]; constructor <;> norm_num
theorem abelian_outside_error_bar : (0 : ℝ) < CAexp := by
  linarith [CAexp_bar.1]

def l1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def l2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
def l3 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]

theorem commutator : l1 * l2 - l2 * l1 = (2 * Complex.I) • l3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [l1, l2, l3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem count : 3 ^ 2 - 1 = 8 := by norm_num

theorem orthogonal : (1 : ℤ) * 1 + (-1) * 1 + 0 * (-2) = 0 ∧ (1 : ℤ) + (-1) + 0 = 0 ∧
    (1 : ℤ) + 1 + (-2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem jet_angle (x1 x2 x3 Q c0 : ℝ) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (hQ : Q ≠ 0)
    (h : 2 * (x1 * Q / 2) * (x2 * Q / 2) * (1 - c0) = (Q - x3 * Q / 2) ^ 2 - (x3 * Q / 2) ^ 2) :
    1 - c0 = 2 * (1 - x3) / (x1 * x2) := by
  have hQ2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
  have h3 : Q ^ 2 * ((1 - c0) * (x1 * x2)) = Q ^ 2 * (2 * (1 - x3)) := by linarith
  have h4 := mul_left_cancel₀ hQ2 h3
  rw [eq_div_iff (mul_ne_zero h1 h2)]; exact h4

theorem jet_example : (1.904 : ℝ) < 2 * (1 - 0.4) / (0.9 * 0.7) ∧
    2 * (1 - 0.4) / (0.9 * 0.7) < (1.905 : ℝ) := by constructor <;> norm_num

theorem b0_from_spin : (3 : ℚ) * ((2 * 1) ^ 2 - 1 / 3) = 11 := by norm_num

theorem free_up_to_16 (n : ℕ) : (0 : ℚ) < 11 - 2 / 3 * n ↔ n ≤ 16 := by
  constructor
  · intro h
    by_contra hc
    have h17 : (17 : ℚ) ≤ n := by exact_mod_cast (by omega : 17 ≤ n)
    linarith
  · intro h
    have h16 : (n : ℚ) ≤ 16 := by exact_mod_cast h
    linarith

theorem qgp_dof : (16 : ℚ) + 7 / 8 * 24 = 37 := by norm_num

end

end WikiPhysics.GluonArticle
