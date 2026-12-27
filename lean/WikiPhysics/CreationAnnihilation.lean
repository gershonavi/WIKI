import Mathlib

/-!
# Creation and annihilation operators (אופרטורי יצירה והשמדה)

What is checked:
* `ladder_commutator_on_n`: on the number state `|n⟩`, `a a†` acts as `√(n+1)·√(n+1) = n + 1` and
  `a† a` as `√n·√n = n`, so `[a, a†] = 1` on every number state.
* `number_commutators`: in any ring, if `a b − b a = 1` (with `b = a†`), then
  `(b a) a − a (b a) = −a` and `(b a) b − b (b a) = b`, i.e. `[N, a] = −a`, `[N, a†] = a†`.
* `energy_ladder`: `ħω((n+1) + 1/2) − ħω(n + 1/2) = ħω`.
* `x_squared_diag`: `⟨n|(a + a†)²|n⟩ = (n+1) + n = 2n + 1`, so `⟨x²⟩ = (ħ/2mω)(2n+1)`.
* `zero_point_example`: for `ω = 2π·1e13 s⁻¹`, `ħω/2` lies between 3.31e-21 and 3.32e-21 J, and
  `zero_point_eV`: between 0.0206 and 0.0207 eV.
* `fermion_algebra`: the 2×2 matrices `c = [[0,1],[0,0]]`, `c† = [[0,0],[1,0]]` satisfy
  `c c† + c† c = 1` and `c c = 0` (Pauli exclusion).
* `coherent_mean_variance`: for a Poisson distribution of mean `μ`, `⟨n²⟩ − ⟨n⟩² = (μ² + μ) − μ² = μ`.
* `fock_dimension`: `M` fermion modes span a Fock space of dimension `2^M`; for `M = 10`, 1024.

**No experimental axiom.** The article is about the operator formalism; the numeric example (zero-
point energy of a 10 THz mode) is a direct evaluation with exact SI constants, not a comparison
with a measurement.
Not checked: the existence and uniqueness of the Fock representation, the field-theory
generalisation, the Jordan–Wigner transformation, and the figure.
-/

namespace WikiPhysics.CreationAnnihilation

noncomputable section

theorem ladder_commutator_on_n (n : ℝ) (hn : 0 ≤ n) :
    Real.sqrt (n + 1) * Real.sqrt (n + 1) - Real.sqrt n * Real.sqrt n = 1 := by
  rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hn]; ring

theorem number_commutators {R : Type*} [Ring R] (a b : R) (h : a * b - b * a = 1) :
    b * a * a - a * (b * a) = -a ∧ b * a * b - b * (b * a) = b := by
  constructor
  · have e : b * a * a - a * (b * a) = -((a * b - b * a) * a) := by noncomm_ring
    rw [e, h, one_mul]
  · have e : b * a * b - b * (b * a) = b * (a * b - b * a) := by noncomm_ring
    rw [e, h, mul_one]

theorem energy_ladder (hbar ω n : ℝ) :
    hbar * ω * ((n + 1) + 1 / 2) - hbar * ω * (n + 1 / 2) = hbar * ω := by ring

theorem x_squared_diag (n : ℝ) (hn : 0 ≤ n) :
    Real.sqrt (n + 1) * Real.sqrt (n + 1) + Real.sqrt n * Real.sqrt n = 2 * n + 1 := by
  rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hn]; ring

/-- Reduced Planck constant (exact SI value of h divided by 2π). -/
def hbar : ℝ := 6.62607015e-34 / (2 * Real.pi)

theorem zero_point_example :
    (3.31e-21 : ℝ) < hbar * (2 * Real.pi * 1e13) / 2 ∧ hbar * (2 * Real.pi * 1e13) / 2 < 3.32e-21 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : hbar * (2 * Real.pi * 1e13) / 2 = 6.62607015e-34 * 1e13 / 2 := by
    unfold hbar
    first | (field_simp; ring) | field_simp | (field_simp; norm_num)
  rw [e]; constructor <;> norm_num

theorem zero_point_eV :
    (0.0206 : ℝ) < 6.62607015e-34 * 1e13 / 2 / 1.602176634e-19 ∧
      6.62607015e-34 * 1e13 / 2 / 1.602176634e-19 < (0.0207 : ℝ) := by
  constructor <;> norm_num

theorem fermion_algebra :
    !![(0 : ℤ), 1; 0, 0] * !![(0 : ℤ), 0; 1, 0] + !![(0 : ℤ), 0; 1, 0] * !![(0 : ℤ), 1; 0, 0] = 1 ∧
      !![(0 : ℤ), 1; 0, 0] * !![(0 : ℤ), 1; 0, 0] = 0 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem coherent_mean_variance (μ : ℝ) : (μ ^ 2 + μ) - μ ^ 2 = μ := by ring

theorem fock_dimension : (2 : ℕ) ^ 10 = 1024 := by norm_num

end

end WikiPhysics.CreationAnnihilation
