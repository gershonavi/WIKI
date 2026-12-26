import Mathlib

/-!
# Principle of indistinguishability of identical particles

Checked:
* exchange eigenvalue: P² = 1 forces the eigenvalue to be ±1;
* the antisymmetric two-particle state vanishes when both particles share a state (Pauli);
* state counting for 2 particles in 2 levels: 4 (distinguishable), 3 (bosons), 1 (fermions),
  and the general formulas g^N, C(N+g-1, N), C(g, N) at these values;
* Gibbs paradox: without the 1/N! the entropy has an extra 2N k ln 2 when (N, V) → (2N, 2V);
  with V/N inside the logarithm it is exactly extensive;
* Hong–Ou–Mandel: r² + t² = 0 for r = i/√2, t = 1/√2.

Experimental axiom: molar entropy of argon at 298.15 K and 1 bar,
S° = 154.846 ± 0.003 J/(mol·K) (CODATA key values). The Sackur–Tetrode value
154.846 is computed numerically in the article (the logarithm is not evaluated in Lean);
the file checks only the final arithmetic R·(16.1237 + 5/2) against the bar.
-/

namespace WikiPhysics.IndistinguishabilityPrinciple

noncomputable section

theorem exchange_eigenvalue (e : ℂ) (h : e ^ 2 = 1) : e = 1 ∨ e = -1 := by
  have : (e - 1) * (e + 1) = 0 := by ring_nf; rw [h]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

theorem pauli (φa φb : ℝ → ℂ) (x1 x2 : ℝ) (hab : φa = φb) :
    φa x1 * φb x2 - φb x1 * φa x2 = 0 := by
  subst hab; ring

theorem counting : (2 : ℕ) ^ 2 = 4 ∧ Nat.choose (2 + 2 - 1) 2 = 3 ∧ Nat.choose 2 2 = 1 := by
  refine ⟨by norm_num, by decide, by decide⟩

/-- entropy per (N k) without 1/N!: ln V + const; with it: ln (V/N) + const -/
theorem gibbs_extra (N V c : ℝ) (hN : 0 < N) (hV : 0 < V) :
    2 * N * (Real.log (2 * V) + c) - 2 * (N * (Real.log V + c)) = 2 * N * Real.log 2 := by
  rw [Real.log_mul (by norm_num) hV.ne']; ring

theorem gibbs_resolved (N V c : ℝ) (hN : 0 < N) (hV : 0 < V) :
    2 * N * (Real.log (2 * V / (2 * N)) + c) = 2 * (N * (Real.log (V / N) + c)) := by
  rw [show 2 * V / (2 * N) = V / N by field_simp]; ring

theorem hom_cancellation :
    (Complex.I / Real.sqrt 2) ^ 2 + ((1 : ℂ) / Real.sqrt 2) ^ 2 = 0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  rw [div_pow, div_pow, h2, Complex.I_sq]; ring

/-- measured standard molar entropy of argon -/
axiom S_Ar : ℝ
axiom S_Ar_bar : 154.843 ≤ S_Ar ∧ S_Ar ≤ 154.849

/-- R (16.1237 + 5/2), with ln(V/Nλ³) = 16.1237 computed outside Lean -/
theorem sackur_tetrode_within_error_bar :
    154.843 ≤ 8.314462618 * ((16.1237 : ℝ) + 5 / 2) ∧ 8.314462618 * ((16.1237 : ℝ) + 5 / 2) ≤ 154.849 := by
  constructor <;> norm_num

end

end WikiPhysics.IndistinguishabilityPrinciple
