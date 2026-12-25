import WikiPhysics.Basic

/-!
# Branching fraction (יחס הסתעפות)

Experimental inputs (axioms):
* PIENU 2015 (PRL 115, 071801): `R_{e/μ} = Γ(π→eν)/Γ(π→μν) = (1.2344 ± 0.0030) × 10⁻⁴`
  (statistical 0.0023 and systematic 0.0019 combined in quadrature);
* PDG: `BR(W → ℓν) = 10.86 ± 0.09 %` (lepton average).

Theory:
* the Standard-Model prediction with radiative corrections, `1.2352 × 10⁻⁴`
  (Cirigliano & Rosell 2007), taken as input — its ±0.0002 is far inside the bar;
* `R_tree = (m_e/m_μ)² ((m_π² − m_e²)/(m_π² − m_μ²))²` with PDG masses (MeV);
* `BR(W→ℓν) = 1/(3 + 6(1 + α_s/π))` with `α_s = 0.120` and π bounds.

Checks:
* `sm_within_error_bar`: the SM value lies in the PIENU bar;
* `tree_level_excluded`: the tree-level value (between 1.283e-4 and 1.284e-4) lies
  above the bar — honest: radiative corrections (−3.7%) are needed;
* `w_within_error_bar` / `naive_w_excluded`: with colour and the QCD factor the
  W leptonic branching fraction lies in the PDG bar; the naive 1/9 does not;
* `channel_fraction`: `N_i(t) = N₀ (Γ_i/Γ)(1 − e^{−t/τ})`, so the ratio of two
  channels is `Γ_i/Γ_j` at every time (algebraic form);
* K-40 partial half-life `1.248e9/0.1072` between 1.164e10 and 1.165e10 years;
* Poisson upper limit: `2.30/(0.5 · 10⁹) = 4.6 × 10⁻⁹`.
-/

namespace WikiPhysics.BranchingFraction

open WikiPhysics

def pienu_bar : Bar := pm 1.2344e-4 0.0030e-4
axiom R_meas : ℝ
axiom R_meas_in : pienu_bar.mem R_meas

def R_sm : ℝ := 1.2352e-4

theorem sm_within_error_bar : pienu_bar.mem R_sm := by
  constructor <;> norm_num [pienu_bar, R_sm]

def me : ℝ := 0.51099895
def mmu : ℝ := 105.6583755
def mpi : ℝ := 139.57039

noncomputable def R_tree : ℝ := (me / mmu) ^ 2 * ((mpi ^ 2 - me ^ 2) / (mpi ^ 2 - mmu ^ 2)) ^ 2

theorem tree_bounds : 1.283e-4 < R_tree ∧ R_tree < 1.284e-4 := by
  constructor <;> norm_num [R_tree, me, mmu, mpi]

theorem tree_level_excluded : pienu_bar.hi < R_tree := by
  have := tree_bounds.1
  simp only [pienu_bar, pm]; norm_num at *; linarith

def w_bar : Bar := pm 0.1086 0.0009
axiom BRW : ℝ
axiom BRW_in : w_bar.mem BRW

noncomputable def BRW_th : ℝ := 1 / (3 + 6 * (1 + 0.120 / Real.pi))

theorem w_within_error_bar : w_bar.mem BRW_th := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  have q1 : 0.120 / Real.pi < 0.0383 := by rw [div_lt_iff₀ hp]; nlinarith
  have q2 : 0.0380 < 0.120 / Real.pi := by rw [lt_div_iff₀ hp]; nlinarith
  have hd : 0 < 3 + 6 * (1 + 0.120 / Real.pi) := by positivity
  simp only [w_bar, pm, BRW_th]
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · rw [div_le_iff₀ hd]; nlinarith

theorem naive_w_excluded : w_bar.hi < (1:ℝ) / 9 := by
  simp only [w_bar, pm]; norm_num

theorem channel_fraction (N0 Gi Gj G x : ℝ) (hG : G ≠ 0) (hj : Gj ≠ 0) (hx : 1 - x ≠ 0) (hN : N0 ≠ 0) :
    (N0 * (Gi / G) * (1 - x)) / (N0 * (Gj / G) * (1 - x)) = Gi / Gj := by
  field_simp

theorem k40_partial : 1.164e10 < (1.248e9:ℝ) / 0.1072 ∧ (1.248e9:ℝ) / 0.1072 < 1.165e10 := by
  constructor <;> norm_num

theorem poisson_limit : (2.30:ℝ) / (0.5 * 1e9) = 4.6e-9 := by norm_num

end WikiPhysics.BranchingFraction
