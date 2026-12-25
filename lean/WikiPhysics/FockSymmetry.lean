import WikiPhysics.Basic

/-!
# Fock symmetry of the hydrogen atom (סימטריית פוק)

**No experimental axiom.** The SO(4) symmetry is an exact property of the Coulomb
Hamiltonian; the file checks the algebra used in the article:
* degeneracy: `Σ_{l=0}^{n−1} (2l + 1) = n²`;
* Pauli's Casimir: `4j(j + 1) + 1 = (2j + 1)²`, so `n = 2j + 1`;
* from `L² + M² + ħ² = −mk²/(2E)` and `L² + M² + ħ² = ħ²n²`: `E = −mk²/(2ħ²n²)`;
* Fock's stereographic map `u = ((p₀² − p²)/(p₀² + p²), 2p₀p/(p₀² + p²))` lands on the unit
  sphere: `((q − s)/(q + s))² + 4qs/(q + s)² = 1` with `q = p₀²`, `s = p²`.
-/

namespace WikiPhysics.FockSymmetry

open Finset

theorem degeneracy (n : ℕ) : ∑ l ∈ range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

theorem casimir (j : ℝ) : 4 * j * (j + 1) + 1 = (2 * j + 1) ^ 2 := by ring

theorem pauli_energy (m k ħ n E : ℝ) (hE : E ≠ 0) (hħ : ħ ≠ 0) (hn : n ≠ 0)
    (h : ħ ^ 2 * n ^ 2 = -(m * k ^ 2) / (2 * E)) : E = -(m * k ^ 2) / (2 * ħ ^ 2 * n ^ 2) := by
  have h2 : ħ ^ 2 * n ^ 2 * (2 * E) = -(m * k ^ 2) := by
    rw [h]; field_simp
  rw [eq_div_iff (by positivity)]
  linarith

theorem stereographic (q s : ℝ) (hq : 0 < q) (hs : 0 ≤ s) :
    ((q - s) / (q + s)) ^ 2 + 4 * q * s / (q + s) ^ 2 = 1 := by
  have : q + s ≠ 0 := by linarith
  rw [div_pow, div_add_div_same, div_eq_one_iff_eq (pow_ne_zero 2 this)]
  ring

end WikiPhysics.FockSymmetry
