import WikiPhysics.Basic

/-!
# Charge conjugation (צימוד מטען)

**Experimental axiom**: the branching ratio of the C-forbidden decay `π⁰ → 3γ`, for which the
Particle Data Group gives the upper limit `< 3.1 × 10⁻⁸` (90 % CL); the bar `[0, 3.1e-8]` is
that limit. Theory: `π⁰` has `C = +1` (it decays to two photons, `(−1)² = +1`), and `n` photons
have `C = (−1)ⁿ`; since `(−1)³ = −1 ≠ +1`, C conservation in electromagnetism forbids the decay,
predicting branching ratio 0, which lies in the bar (`pi0_three_photon_within_error_bar`).

Exact checks:
* `C² = 1`, so the eigenvalues of C are `±1` (for a real number `c`, `c² = 1 → c = ±1`);
* positronium `C = (−1)^{L+S}`: para (`L = 0, S = 0`) `+1` → even photon number, ortho
  (`S = 1`) `−1` → odd photon number;
* the Pauli-matrix identity behind charge conjugation of Weyl spinors,
  `σ₂ σₖ* σ₂ = −σₖ` for `k = 1, 2, 3` (checked entrywise as complex 2×2 matrices).
-/

namespace WikiPhysics.ChargeConjugation

open WikiPhysics Complex Matrix

theorem eigen_pm_one (c : ℝ) (h : c ^ 2 = 1) : c = 1 ∨ c = -1 := by
  have : (c - 1) * (c + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

theorem photon_C : (-1 : ℤ) ^ 2 = 1 ∧ (-1 : ℤ) ^ 3 = -1 := by norm_num

theorem positronium : (-1 : ℤ) ^ (0 + 0) = 1 ∧ (-1 : ℤ) ^ (0 + 1) = -1 := by norm_num

def σ1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σ2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
def σ3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
/-- entrywise complex conjugates -/
def σ2c : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -I, 0]

theorem conj1 : σ2 * σ1 * σ2 = -σ1 := by
  unfold σ1 σ2; rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem conj2 : σ2 * σ2c * σ2 = -σ2 := by
  unfold σ2 σ2c; rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

theorem conj3 : σ2 * σ3 * σ2 = -σ3 := by
  unfold σ2 σ3; rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

axiom BR_pi0_3g : ℝ
def br_bar : Bar := ⟨0, 3.1e-8⟩
axiom BR_pi0_3g_bar : br_bar.mem BR_pi0_3g

/-- C conservation: amplitude vanishes unless `C(initial) = C(final)`; predicted BR = 0. -/
noncomputable def br_theory : ℝ := if ((-1 : ℤ) ^ 2 = (-1 : ℤ) ^ 3) then 1 else 0

theorem pi0_three_photon_within_error_bar : br_bar.mem br_theory := by
  simp only [br_bar, Bar.mem, br_theory]; norm_num

end WikiPhysics.ChargeConjugation
