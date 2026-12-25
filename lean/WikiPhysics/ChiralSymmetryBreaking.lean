import WikiPhysics.Basic

/-!
# Chiral symmetry breaking (שבירת סימטריה כירלית)

**Experimental axiom:** the pion–nucleon sigma term extracted from pionic-atom data with
Roy–Steiner equations, `σ_πN = 59.1 ± 3.5 MeV` (Hoferichter et al. 2015; published bar).
`naive_sum_outside_error_bar`: the naive valence sum `2m_u + m_d = 9.02 MeV` (PDG masses)
is far below it — the light-quark masses contribute to the nucleon mass through the
sigma term, not through the naive sum. (Lattice determinations give somewhat smaller
values, ~40–45 MeV; the conclusion is the same.)

Exact checks:
* `projector_idem`, `projector_orth`, `projector_sum`: in the chiral (Weyl) basis
  `γ⁵ = diag(−1,−1,1,1)`, the projectors `P_L = (1−γ⁵)/2 = diag(1,1,0,0)` and
  `P_R = diag(0,0,1,1)` are idempotent, orthogonal and sum to 1;
* `njl_critical`: in the chiral limit the NJL gap equation `1 = 2G N_c N_f Λ²/(2π²)`
  gives the critical coupling `G Λ² = π²/(N_c N_f)`, and for `N_c = 3`, `N_f = 2` it lies
  in (1.644, 1.646);
* `quark_mass_fraction`: `9.02/938.272 ∈ (0.0096, 0.0097)`.
-/

namespace WikiPhysics.ChiralSymmetryBreaking

open WikiPhysics Matrix

def dL : Fin 4 → ℝ := ![1, 1, 0, 0]
def dR : Fin 4 → ℝ := ![0, 0, 1, 1]

theorem projector_idem : diagonal dL * diagonal dL = diagonal dL ∧
    diagonal dR * diagonal dR = diagonal dR := by
  constructor
  · rw [diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp [dL]
  · rw [diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp [dR]

theorem projector_orth : diagonal dL * diagonal dR = 0 := by
  rw [diagonal_mul_diagonal, ← diagonal_zero]; congr 1; funext i; fin_cases i <;> simp [dL, dR]

theorem projector_sum : diagonal dL + diagonal dR = 1 := by
  rw [diagonal_add, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp [dL, dR]

theorem njl_critical (G L Nc Nf : ℝ) (hc : Nc ≠ 0) (hf : Nf ≠ 0) (hL : L ≠ 0)
    (h : 1 = 2 * G * Nc * Nf * L ^ 2 / (2 * Real.pi ^ 2)) :
    G * L ^ 2 = Real.pi ^ 2 / (Nc * Nf) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [eq_div_iff (mul_ne_zero hc hf)]
  field_simp at h
  linarith

theorem njl_critical_value :
    (1.644:ℝ) < Real.pi ^ 2 / (3 * 2) ∧ Real.pi ^ 2 / (3 * 2) < 1.646 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem quark_mass_fraction : (0.0096:ℝ) < (2 * 2.16 + 4.70) / 938.272 ∧
    (2 * 2.16 + 4.70) / (938.272:ℝ) < 0.0097 := by
  constructor <;> norm_num

axiom sigmaPiN : ℝ
noncomputable def sigmaBar : Bar := pm 59.1 3.5
axiom sigmaPiN_bar : sigmaBar.mem sigmaPiN

theorem naive_sum_outside_error_bar : (2 * 2.16 + 4.70 : ℝ) < sigmaBar.lo := by
  show (2 * 2.16 + 4.70 : ℝ) < 59.1 - 3.5
  norm_num

end WikiPhysics.ChiralSymmetryBreaking
