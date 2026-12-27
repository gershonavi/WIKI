import WikiPhysics.Basic

/-!
# Fermi coupling constant (קבוע פרמי)

Checks of the derivations and worked numbers in the article. Natural units (GeV); `ħ` in GeV·s.

Inputs (definitions, not measurements of this file): `G_F = 1.1663787×10⁻⁵ GeV⁻²` (PDG value),
`m_μ = 0.1056583755 GeV`, `mₑ = 0.51099895×10⁻³ GeV`, `ħ = 6.582119569×10⁻²⁵ GeV·s`,
`α = 1/137.036`. They are quoted from memory.

Exact:
* `dim_count`: four fermion fields (`[E]^{3/2}` each) times `G_F` (`[E]^{−2}`) give `[E]^4`.
* `vev_relation`: `g²/(8 (g v/2)²) = 1/(2v²)`, so `G_F/√2 = 1/(2v²)`.
* `michel_total`: `∫₀¹ 2x²(3 − 2x) dx = 1`; `michel_mean`: `∫₀¹ x·2x²(3 − 2x) dx = 0.7`.

Worked numbers:
* `v_sq`: `1/(√2 G_F) ∈ (246.2², 246.3²)`, i.e. `v ≈ 246.2` GeV.
* `GF_from_gMW`: `√2·0.6517²/(8·80.37²) ∈ (1.16, 1.165)×10⁻⁵`.
* `MW_sq_alphaMZ`: `π/(127.95·√2 G_F·0.23122) ∈ (6400, 6480)` GeV², `M_W ≈ 80.2` GeV.
* `unitarity_scale`: `1/G_F ∈ (292², 293²)` GeV².
* `tau_tree_value`: `ħ·192π³/(G_F² m_μ⁵) ∈ (2.1870, 2.1875)` μs.
* `rad_value`: `1 + (α/2π)(25/4 − π²) ∈ (0.99579, 0.99581)`; `ps_value`: `1 − 8mₑ²/m_μ² ∈ (0.99981, 0.99982)`.
* `tau_oneloop_value`: the corrected lifetime lies in `(2.1965, 2.1972)` μs.
* `sigma_nu_e`: `G_F² s/π · 0.3893794×10⁻²⁷ cm² ∈ (1.70, 1.75)×10⁻⁴⁰` cm² for `s = 0.01022` GeV².
* `lead_mfp`: `1/(n_e σ) ∈ (2.1, 2.2)×10¹⁵` cm in lead.
* `msw_potential`: `√2 G_F (ħc)³ n_e ∈ (7.5, 7.7)×10⁻¹² eV` for `n_e = 6×10²⁵` cm⁻³.

Experiment (two axioms):
* `tau_mu`: the muon lifetime, published bar `2.1969811 ± 0.0000022` μs (MuLan/PDG, quoted from
  memory). `tau_tree_outside_error_bar`: the tree-level lifetime is below the bar (it misses
  the 0.44 % corrections). `tau_oneloop_agrees`: with the phase-space and one-loop radiative
  factors the prediction agrees with the measurement to better than `6×10⁻¹⁰` s (3×10⁻⁴
  relative); the remaining difference (about 5 ppm) is from higher orders not computed here.
* `B_tau_e`: the branching ratio `B(τ → e ν ν̄)`. The bar `[0.1774, 0.1790]` is **ours**, about two
  standard deviations around 17.82 % (quoted from memory). `B_tau_e_within_error_bar`: the
  universality prediction `(τ_τ/τ_μ)(m_τ/m_μ)⁵` with `τ_τ = 290.3` fs and `m_τ = 1.77686` GeV
  (inputs from memory) lies inside the bar.
-/

namespace WikiPhysics.FermiConstant

noncomputable section

def GF : ℝ := 1.1663787e-5
def mmu : ℝ := 0.1056583755
def mel : ℝ := 0.51099895e-3
def hbarGeV : ℝ := 6.582119569e-25
def alpha0 : ℝ := 1 / 137.036

theorem dim_count : 4 * (3 / 2 : ℝ) + (-2) = 4 := by norm_num

theorem vev_relation (g v : ℝ) (hg : g ≠ 0) (hv : v ≠ 0) :
    g ^ 2 / (8 * (g * v / 2) ^ 2) = 1 / (2 * v ^ 2) := by
  first | (field_simp; ring) | field_simp

theorem michel_total : ∫ x in (0 : ℝ)..1, 2 * x ^ 2 * (3 - 2 * x) = 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 2 * x ^ 3 - x ^ 4) (2 * x ^ 2 * (3 - 2 * x)) x := by
    intro x _
    have h := ((hasDerivAt_pow 3 x).const_mul 2).sub (hasDerivAt_pow 4 x)
    convert h using 1
    first | (norm_num; ring) | norm_num | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

theorem michel_mean : ∫ x in (0 : ℝ)..1, x * (2 * x ^ 2 * (3 - 2 * x)) = 0.7 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 3 / 2 * x ^ 4 - 4 / 5 * x ^ 5) (x * (2 * x ^ 2 * (3 - 2 * x))) x := by
    intro x _
    have h := ((hasDerivAt_pow 4 x).const_mul (3 / 2)).sub ((hasDerivAt_pow 5 x).const_mul (4 / 5))
    convert h using 1
    first | (norm_num; ring) | norm_num | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

theorem sqrt2_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · have h : Real.sqrt ((1.4142 : ℝ) ^ 2) < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  · have h : Real.sqrt 2 < Real.sqrt ((1.4143 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h

theorem v_sq : (246.2 : ℝ) ^ 2 < 1 / (Real.sqrt 2 * GF) ∧ 1 / (Real.sqrt 2 * GF) < (246.3 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  have hp : 0 < Real.sqrt 2 * GF := by unfold GF; positivity
  constructor
  · rw [lt_div_iff₀ hp]; unfold GF; nlinarith
  · rw [div_lt_iff₀ hp]; unfold GF; nlinarith

theorem GF_from_gMW :
    (1.16e-5 : ℝ) < Real.sqrt 2 * 0.6517 ^ 2 / (8 * 80.37 ^ 2) ∧
      Real.sqrt 2 * 0.6517 ^ 2 / (8 * 80.37 ^ 2) < 1.165e-5 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem MW_sq_alphaMZ :
    (6400 : ℝ) < Real.pi / (127.95 * (Real.sqrt 2 * GF) * 0.23122) ∧
      Real.pi / (127.95 * (Real.sqrt 2 * GF) * 0.23122) < 6480 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 127.95 * (Real.sqrt 2 * GF) * 0.23122 := by unfold GF; positivity
  constructor
  · rw [lt_div_iff₀ hp]; unfold GF; nlinarith
  · rw [div_lt_iff₀ hp]; unfold GF; nlinarith

theorem unitarity_scale : (292 : ℝ) ^ 2 < 1 / GF ∧ 1 / GF < (293 : ℝ) ^ 2 := by
  constructor <;> norm_num [GF]

theorem pi_cube_bounds : (31.003 : ℝ) < Real.pi ^ 3 ∧ Real.pi ^ 3 < 31.007 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp0 : 0 < Real.pi := Real.pi_pos
  have l2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have u2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  constructor
  · have : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := by nlinarith
    norm_num at this ⊢; linarith
  · have : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by nlinarith
    norm_num at this ⊢; linarith

def tauTree : ℝ := hbarGeV * 192 * Real.pi ^ 3 / (GF ^ 2 * mmu ^ 5)

theorem tau_tree_value : (2.1870e-6 : ℝ) < tauTree ∧ tauTree < 2.1875e-6 := by
  obtain ⟨h1, h2⟩ := pi_cube_bounds
  unfold tauTree hbarGeV GF mmu
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

def rad : ℝ := 1 + alpha0 / (2 * Real.pi) * (25 / 4 - Real.pi ^ 2)

theorem rad_value : (0.99579 : ℝ) < rad ∧ rad < 0.99581 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp0 : 0 < Real.pi := Real.pi_pos
  have key : rad = 1 + alpha0 * (25 / (8 * Real.pi) - Real.pi / 2) := by
    unfold rad
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    first | (field_simp; ring) | field_simp
  have a1 : 25 / (8 * Real.pi) < 0.9948 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have a2 : 0.9947 < 25 / (8 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  rw [key]; unfold alpha0
  constructor <;> nlinarith

def ps : ℝ := 1 - 8 * (mel / mmu) ^ 2

theorem ps_value : (0.99981 : ℝ) < ps ∧ ps < 0.99982 := by
  constructor <;> norm_num [ps, mel, mmu]

def tauOneLoop : ℝ := tauTree / (rad * ps)

theorem tau_oneloop_value : (2.1965e-6 : ℝ) < tauOneLoop ∧ tauOneLoop < 2.1972e-6 := by
  obtain ⟨t1, t2⟩ := tau_tree_value
  obtain ⟨r1, r2⟩ := rad_value
  obtain ⟨q1, q2⟩ := ps_value
  have hpos : 0 < rad * ps := mul_pos (by linarith) (by linarith)
  have hu : rad * ps < 0.99581 * 0.99982 := mul_lt_mul'' r2 q2 (by linarith) (by linarith)
  have hl : 0.99579 * 0.99981 < rad * ps := mul_lt_mul'' r1 q1 (by norm_num) (by norm_num)
  unfold tauOneLoop
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem sigma_nu_e :
    (1.70e-40 : ℝ) < GF ^ 2 * 0.01022 / Real.pi * 0.3893794e-27 ∧
      GF ^ 2 * 0.01022 / Real.pi * 0.3893794e-27 < 1.75e-40 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have e : GF ^ 2 * 0.01022 / Real.pi * 0.3893794e-27 = (GF ^ 2 * 0.01022 * 0.3893794e-27) / Real.pi := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]; unfold GF; nlinarith
  · rw [div_lt_iff₀ hp]; unfold GF; nlinarith

theorem lead_mfp :
    (2.1e15 : ℝ) < 1 / (11.34 * WikiPhysics.NA * 82 / 207.2 * 1.72e-40) ∧
      1 / (11.34 * WikiPhysics.NA * 82 / 207.2 * 1.72e-40) < 2.2e15 := by
  constructor <;> norm_num [WikiPhysics.NA]

theorem msw_potential :
    (7.5e-12 : ℝ) < Real.sqrt 2 * (GF * (1.973269804e-14) ^ 3 * 1e9) * 6e25 ∧
      Real.sqrt 2 * (GF * (1.973269804e-14) ^ 3 * 1e9) * 6e25 < 7.7e-12 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  unfold GF
  constructor <;> nlinarith

/-! ## Experiment -/

/-- Muon lifetime in seconds (unknown real number). -/
axiom tau_mu : ℝ
/-- Published bar: 2.1969811 ± 0.0000022 μs. -/
axiom tau_mu_bar : (2.1969789e-6 : ℝ) ≤ tau_mu ∧ tau_mu ≤ 2.1969833e-6

theorem tau_tree_outside_error_bar : tauTree < tau_mu := by
  have h := tau_tree_value.2
  have h2 := tau_mu_bar.1
  linarith

theorem tau_oneloop_agrees : |tauOneLoop - tau_mu| < 6e-10 := by
  obtain ⟨a1, a2⟩ := tau_oneloop_value
  obtain ⟨b1, b2⟩ := tau_mu_bar
  rw [abs_lt]; constructor <;> linarith

/-- Branching ratio of τ → e ν ν̄ (unknown real number). -/
axiom B_tau_e : ℝ
/-- Our bar, about two standard deviations around 17.82 % (quoted from memory). -/
axiom B_tau_e_bar : (0.1774 : ℝ) ≤ B_tau_e ∧ B_tau_e ≤ 0.1790

def BtauPred : ℝ := 290.3e-15 / 2.1969811e-6 * (1.77686 / mmu) ^ 5

theorem B_tau_e_within_error_bar : (0.1774 : ℝ) ≤ BtauPred ∧ BtauPred ≤ 0.1790 := by
  constructor <;> norm_num [BtauPred, mmu]

end

end WikiPhysics.FermiConstant
