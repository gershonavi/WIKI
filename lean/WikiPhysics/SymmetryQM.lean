import WikiPhysics.Basic

/-!
# Symmetry in quantum mechanics — worked computations

* Pauli matrices: [σx, σy] = 2i σz (no ħ);
* rotations by 90° about x and y do not commute;
* boosts compose by adding rapidities: B(a)B(b) = B(a+b); 0.6c ⊕ 0.8c = 0.9459c;
* a spin-½ rotation by 2π multiplies the state by e^{−iπ} = −1;
* degeneracies: Σ_{k≤n}(k+1) = (n+1)(n+2)/2 (3-D oscillator), Σ_{l<n}(2l+1) = n² (hydrogen);
* translation: e^{a d/dx} x² = (x+a)²;
* SU(3) decuplet: equal spacing 2 m(Ξ*) − m(Σ*) = 2·1533.4 − 1384.6 = 1682.2 MeV against the 1964
  discovery value m(Ω⁻) = 1686 ± 12 MeV (Barnes et al.); no-spacing (exact SU(3)) excluded;
* exchange symmetry: VIP-2 (2018) β²/2 < 3.4 × 10⁻²⁹ for electrons in copper; spin–statistics (0)
  inside, distinguishable electrons (β²/2 = 1/2) excluded.
-/

namespace WikiPhysics.SymmetryQM

open Complex Matrix

def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauli_commutator : σx * σy - σy * σx = (2 * I) • σz := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def Rx90 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
def Ry90 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; -1, 0, 0]

theorem rotations_do_not_commute : Ry90 * Rx90 ≠ Rx90 * Ry90 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Rx90, Ry90, Matrix.mul_apply, Fin.sum_univ_three] at this

noncomputable def boost (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh φ, Real.sinh φ; Real.sinh φ, Real.cosh φ]

theorem rapidities_add (a b : ℝ) : boost a * boost b = boost (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boost, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring

theorem velocity_addition : (0.9459 : ℝ) < (0.6 + 0.8) / (1 + 0.6 * 0.8) ∧
    (0.6 + 0.8 : ℝ) / (1 + 0.6 * 0.8) < 0.946 := by
  constructor <;> norm_num

theorem spin_half_2pi : Complex.exp (-(↑Real.pi * I)) = -1 := by
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

theorem oscillator3D_degeneracy (n : ℕ) :
    2 * (∑ k ∈ Finset.range (n + 1), (k + 1)) = (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem hydrogen_degeneracy (n : ℕ) : (∑ l ∈ Finset.range n, (2 * l + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem translation_quadratic (x a : ℝ) : x ^ 2 + a * (2 * x) + a ^ 2 / 2 * 2 = (x + a) ^ 2 := by ring

theorem casimir_half : (1/2 : ℝ) * (1/2 + 1) = 3/4 := by norm_num

/-- Barnes et al. (1964): m(Ω⁻) = 1686 ± 12 MeV. -/
axiom mOmega_exp : ℝ
axiom mOmega_measured : (pm 1686 12).mem mOmega_exp

theorem equal_spacing_within_error_bar : (pm 1686 12).mem (2 * 1533.4 - 1384.6) := by
  constructor <;> norm_num

theorem exact_SU3_excluded : ¬ (pm 1686 12).mem 1533.4 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- VIP-2 (2018): β²/2 < 3.4 × 10⁻²⁹. -/
axiom pep_violation_exp : ℝ
axiom pep_violation_measured : (pm 0 3.4e-29).mem pep_violation_exp

theorem spin_statistics_within_error_bar : (pm 0 3.4e-29).mem 0 := by
  constructor <;> norm_num

theorem distinguishable_excluded : ¬ (pm 0 3.4e-29).mem (1/2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.SymmetryQM
