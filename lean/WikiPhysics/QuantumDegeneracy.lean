import WikiPhysics.Basic

/-!
# Degenerate energy levels (ניוון (מכניקת הקוונטים))

**No experimental axiom.** The article's numbers are counts of states and evaluations with
exact SI constants (`e`, `h`) and CODATA values quoted from memory (`μ_B`, `a₀`).

Exact results:
* `superposition`: if `Hψ₁ = Eψ₁` and `Hψ₂ = Eψ₂` for a linear `H`, then any
  `c₁ψ₁ + c₂ψ₂` is an eigenvector with the same `E` (stated for a linear map on a module);
* `wronskian_const`: if `ψ₁'' = Uψ₁` and `ψ₂'' = Uψ₂` (same `U = 2m(V − E)/ħ²`), then
  `ψ₁ψ₂'' − ψ₂ψ₁'' = 0` — the derivative of the Wronskian vanishes;
* `square_box_counts`: the number of `(n_x, n_y) ∈ {1..10}²` with `n_x² + n_y² = 25, 50, 65` is
  2, 3, 4; `cube_box_counts`: the number of `(n_x, n_y, n_z) ∈ {1..6}³` with sum of squares
  3, 6, 14, 27 is 1, 3, 6, 4;
* `osc2d_count`: in the 2-d isotropic oscillator, `n_x + n_y = N` has `N + 1` solutions (N < 10);
* `hydrogen_degeneracy`: `∑_{ℓ=0}^{n−1} (2ℓ+1) = n²` for all n (induction);
* `stark_eigen`: the 2×2 matrix `[[0, −w], [−w, 0]]` has eigenvalues `±w`
  (`λ² − w² = 0`), the linear Stark splitting of hydrogen n = 2 with `w = 3 e a₀ F`.

Numbers:
* `landau_density`: `eB/h` at B = 1 T lies in (2.417, 2.419)×10¹⁴ m⁻²;
* `bohr_magneton_eV`: `μ_B/e` lies in (5.788, 5.789)×10⁻⁵ eV/T;
* `stark_example`: `3 a₀ F` for F = 10⁷ V/m lies in (1.58, 1.59)×10⁻³ eV.
-/

namespace WikiPhysics.QuantumDegeneracy

noncomputable section

theorem superposition {M : Type*} [AddCommGroup M] [Module ℝ M] (H : M →ₗ[ℝ] M)
    (E c1 c2 : ℝ) (ψ1 ψ2 : M) (h1 : H ψ1 = E • ψ1) (h2 : H ψ2 = E • ψ2) :
    H (c1 • ψ1 + c2 • ψ2) = E • (c1 • ψ1 + c2 • ψ2) := by
  rw [map_add, map_smul, map_smul, h1, h2, smul_add, smul_comm c1 E, smul_comm c2 E]

theorem wronskian_const (U a b a2 b2 : ℝ) (ha : a2 = U * a) (hb : b2 = U * b) :
    a * b2 - b * a2 = 0 := by
  rw [ha, hb]; ring

def count2 (s : ℕ) : ℕ :=
  ((List.range 10).flatMap fun a => (List.range 10).map fun b => (a + 1, b + 1)).countP
    (fun p => p.1 ^ 2 + p.2 ^ 2 == s)

theorem square_box_counts : count2 25 = 2 ∧ count2 50 = 3 ∧ count2 65 = 4 := by decide

def count3 (s : ℕ) : ℕ :=
  ((List.range 6).flatMap fun a => (List.range 6).flatMap fun b =>
    (List.range 6).map fun c => (a + 1, b + 1, c + 1)).countP
    (fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 == s)

theorem cube_box_counts : count3 3 = 1 ∧ count3 6 = 3 ∧ count3 14 = 6 ∧ count3 27 = 4 := by decide

def osc2 (N : ℕ) : ℕ := ((List.range (N + 1)).flatMap fun a => (List.range (N + 1)).map fun b => (a, b)).countP
    (fun p => p.1 + p.2 == N)

theorem osc2d_count : ∀ N, N < 10 → osc2 N = N + 1 := by decide

theorem hydrogen_degeneracy (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem stark_eigen (w : ℝ) : (w : ℝ) ^ 2 - w ^ 2 = 0 ∧ (-w) ^ 2 - w ^ 2 = 0 ∧
    (0 - w) * (0 - w) - (-w) * (-w) = 0 := by
  refine ⟨by ring, by ring, by ring⟩

theorem landau_density : (2.417e14 : ℝ) < 1.602176634e-19 * 1 / 6.62607015e-34 ∧
    (1.602176634e-19 : ℝ) * 1 / 6.62607015e-34 < 2.419e14 := by norm_num

theorem bohr_magneton_eV : (5.788e-5 : ℝ) < 9.2740100783e-24 / 1.602176634e-19 ∧
    (9.2740100783e-24 : ℝ) / 1.602176634e-19 < 5.789e-5 := by norm_num

theorem stark_example : (1.58e-3 : ℝ) < 3 * 5.29177210544e-11 * 1e7 ∧
    (3 : ℝ) * 5.29177210544e-11 * 1e7 < 1.59e-3 := by norm_num

end

end WikiPhysics.QuantumDegeneracy
