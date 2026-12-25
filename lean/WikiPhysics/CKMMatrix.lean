import WikiPhysics.Basic

/-!
# Cabibbo–Kobayashi–Maskawa matrix (מטריצת קביבו–קובאיאשי–מסקאווה)

Experimental axioms (Particle Data Group, Review of Particle Physics 2026, direct
determinations, 1σ bars): `|V_ud| = 0.97367 ± 0.00032`, `|V_us| = 0.22431 ± 0.00085`,
`|V_ub| = (3.89 ± 0.16) × 10⁻³`, `|V_cb| = (40.7 ± 1.3) × 10⁻³`.

What is proved:
* exact algebra: the 2×2 Cabibbo rotation is orthogonal; the first row of the standard
  (Chau–Keung) parametrization has unit norm; parameter counting
  `N² − (2N − 1) = (N − 1)²` and `2(N−1)² = N(N−1) + (N−1)(N−2)`;
* **first-row test:** if each element lies in its 1σ interval, then
  `0.99735 ≤ |V_ud|² + |V_us|² + |V_ub|² ≤ 0.99937`, so the sum is strictly below 1. This is
  a worst-case propagation of 1σ bars, not a statistical exclusion; PDG quotes
  `0.9984 ± 0.0007`, a 2.3σ tension (the "Cabibbo angle anomaly"). Unitarity (`= 1`) is
  therefore NOT shown to lie in the bar;
* **Wolfenstein check:** with the global-fit inputs `λ = 0.22517`, `A = 0.826`,
  `ρ̄ = 0.1576`, `η̄ = 0.3556` (used as inputs, not as axioms), the predictions
  `|V_cb| = Aλ²` and `|V_ub| = Aλ³√(ρ̄² + η̄²)/(1 − λ²/2)` lie inside the direct
  bars. (The global fit itself uses these measurements, so the check is a consistency
  check, not an independent prediction.)
-/

namespace WikiPhysics.CKMMatrix

open WikiPhysics Real

/-! ## Exact algebra -/

theorem cabibbo_rows (θ : ℝ) :
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 ∧
    Real.cos θ * (-Real.sin θ) + Real.sin θ * Real.cos θ = 0 := by
  constructor
  · exact Real.cos_sq_add_sin_sq θ
  · ring

theorem standard_first_row (c12 s12 c13 s13 : ℝ) (h12 : c12 ^ 2 + s12 ^ 2 = 1)
    (h13 : c13 ^ 2 + s13 ^ 2 = 1) :
    (c12 * c13) ^ 2 + (s12 * c13) ^ 2 + s13 ^ 2 = 1 := by
  linear_combination c13 ^ 2 * h12 + h13

theorem parameter_count (N : ℤ) : N ^ 2 - (2 * N - 1) = (N - 1) ^ 2 := by ring

theorem angles_plus_phases (N : ℤ) : 2 * (N - 1) ^ 2 = N * (N - 1) + (N - 1) * (N - 2) := by ring

/-- Three generations: 3 angles and 1 phase; two generations: 1 angle, 0 phases. -/
theorem three_generations : (3 * (3 - 1) / 2, (3 - 1) * (3 - 2) / 2) = (3, 1) ∧
    (2 * (2 - 1) / 2, (2 - 1) * (2 - 2) / 2) = (1, 0) := by decide

/-! ## First row -/

axiom Vud : ℝ
axiom Vud_bar : (0.97367 - 0.00032:ℝ) ≤ Vud ∧ Vud ≤ 0.97367 + 0.00032
axiom Vus : ℝ
axiom Vus_bar : (0.22431 - 0.00085:ℝ) ≤ Vus ∧ Vus ≤ 0.22431 + 0.00085
axiom Vub : ℝ
axiom Vub_bar : (3.89e-3 - 0.16e-3:ℝ) ≤ Vub ∧ Vub ≤ 3.89e-3 + 0.16e-3
axiom Vcb : ℝ
axiom Vcb_bar : (40.7e-3 - 1.3e-3:ℝ) ≤ Vcb ∧ Vcb ≤ 40.7e-3 + 1.3e-3

lemma sq_bounds (x lo hi : ℝ) (h0 : 0 ≤ lo) (h : lo ≤ x ∧ x ≤ hi) : lo ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ hi ^ 2 := by
  constructor
  · exact pow_le_pow_left₀ h0 h.1 2
  · exact pow_le_pow_left₀ (le_trans h0 h.1) h.2 2

theorem first_row_bounds :
    (0.99735:ℝ) ≤ Vud ^ 2 + Vus ^ 2 + Vub ^ 2 ∧ Vud ^ 2 + Vus ^ 2 + Vub ^ 2 ≤ 0.99937 := by
  have a := sq_bounds Vud _ _ (by norm_num) Vud_bar
  have b := sq_bounds Vus _ _ (by norm_num) Vus_bar
  have c := sq_bounds Vub _ _ (by norm_num) Vub_bar
  norm_num at a b c
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- Worst-case 1σ propagation: the first-row sum is below 1. -/
theorem first_row_below_one : Vud ^ 2 + Vus ^ 2 + Vub ^ 2 < 1 := by
  have := first_row_bounds.2; linarith

/-! ## Wolfenstein parametrization (global-fit inputs) -/

def lam : ℝ := 0.22517
def A : ℝ := 0.826
def rhob : ℝ := 0.1576
def etab : ℝ := 0.3556

def Vcb_theory : ℝ := A * lam ^ 2

def Vcb_bar_def : Bar := pm 40.7e-3 1.3e-3

theorem Vcb_within_error_bar : Vcb_bar_def.mem Vcb_theory := by
  unfold Vcb_bar_def Vcb_theory A lam; constructor <;> norm_num

noncomputable def Vub_theory : ℝ :=
  Real.sqrt ((A * lam ^ 3) ^ 2 * (rhob ^ 2 + etab ^ 2) / (1 - lam ^ 2 / 2) ^ 2)

def Vub_bar_def : Bar := pm 3.89e-3 0.16e-3

theorem Vub_within_error_bar : Vub_bar_def.mem Vub_theory := by
  unfold Vub_bar_def Vub_theory
  simp only [pm]
  constructor
  · apply le_of_lt
    rw [Real.lt_sqrt (by norm_num)]
    unfold A lam rhob etab; norm_num
  · apply le_of_lt
    rw [Real.sqrt_lt' (by norm_num)]
    unfold A lam rhob etab; norm_num

end WikiPhysics.CKMMatrix
