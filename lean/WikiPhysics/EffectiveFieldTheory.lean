import WikiPhysics.Basic

/-!
# Effective field theory — תורת שדות אפקטיבית

Exact checks of the derivations in the article:
* `propagator_expansion`: `1/(M² − q²) = 1/M² + q²/M⁴ + q⁴/(M⁴(M² − q²))` exactly, so the
  remainder after two terms is of relative order `(q/M)⁴`; `truncation_example`: at q = 0.3M the
  two-term truncation `1 + 0.09` differs from `1/(1 − 0.09)` by less than 0.9%;
* `fermi_matching`: `G_F/√2 = g²/(8M_W²)` gives `g² = 8M_W²G_F/√2 ∈ (0.4261, 0.4263)` for
  M_W = 80.3692 GeV, G_F = 1.1663788·10⁻⁵ GeV⁻² (inputs);
* `seesaw_scale`: `Λ = v²/m_ν` for v = 246 GeV, m_ν = 0.05 eV is 1.21032·10¹⁵ GeV;
* `chiral_scale`: `4π f_π ∈ (1.158, 1.159)` GeV for f_π = 92.2 MeV;
* `rayleigh_ratio`: `(700/450)⁴ ∈ (5.85, 5.86)` (the ω⁴ law of Rayleigh scattering);
* `schwinger_field`: `E_c = m_e²c³/(eħ) ∈ (1.32, 1.33)·10¹⁸ V/m` (CODATA bar on m_e).

**Experimental axiom (published bar).** The muon lifetime,
`τ_μ ∈ [2.1969789, 2.1969833]·10⁻⁶ s` (MuLan, 2.1969811(22) µs).
`fermi_tree_outside_error_bar`: the tree-level Fermi-theory value `192π³ħ/(G_F² m_μ⁵)` (`hbar_rewrite`) with
m_μ = 0.1056583755 GeV lies below 2.19·10⁻⁶ s, outside the bar (the 0.4% gap is the QED radiative
correction). Note that G_F itself is extracted from τ_μ including those corrections, so this is
a check of the size of the correction, not an independent prediction.
-/

namespace WikiPhysics.EffectiveFieldTheory

open Real

theorem propagator_expansion (M q : ℝ) (hM : M ≠ 0) (hq : M ^ 2 - q ^ 2 ≠ 0) :
    1 / (M ^ 2 - q ^ 2) = 1 / M ^ 2 + q ^ 2 / M ^ 4 + q ^ 4 / (M ^ 4 * (M ^ 2 - q ^ 2)) := by
  first | (field_simp; ring) | field_simp

theorem truncation_example : (1 / (1 - 0.09 : ℝ) - (1 + 0.09)) / (1 / (1 - 0.09)) < 0.009 := by
  norm_num

lemma sqrt2_bounds : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · have h : (1.41421 : ℝ) = Real.sqrt (1.41421 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h : (1.41422 : ℝ) = Real.sqrt (1.41422 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem fermi_matching : (0.4261 : ℝ) < 8 * 80.3692 ^ 2 * 1.1663788e-5 / Real.sqrt 2 ∧
    8 * 80.3692 ^ 2 * 1.1663788e-5 / Real.sqrt 2 < 0.4263 := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  have hs : 0 < Real.sqrt 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

theorem seesaw_scale : (246 : ℝ) ^ 2 / 0.05e-9 = 1.21032e15 := by norm_num

theorem chiral_scale : (1.158 : ℝ) < 4 * π * 0.0922 ∧ 4 * π * 0.0922 < 1.159 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem rayleigh_ratio : (5.85 : ℝ) < (700 / 450) ^ 4 ∧ ((700 : ℝ) / 450) ^ 4 < 5.86 := by norm_num

theorem schwinger_field :
    (1.32e18 : ℝ) < m_e ^ 2 * c ^ 3 / (e * (h / (2 * π))) ∧
    m_e ^ 2 * c ^ 3 / (e * (h / (2 * π))) < 1.33e18 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  have sq1 : (9.1093837111e-31 : ℝ) ^ 2 ≤ m_e ^ 2 := pow_le_pow_left₀ (by norm_num) m1 2
  have sq2 : m_e ^ 2 ≤ (9.1093837167e-31 : ℝ) ^ 2 := pow_le_pow_left₀ hm.le m2 2
  have key : m_e ^ 2 * c ^ 3 / (e * (h / (2 * π))) = 2 * π * m_e ^ 2 * c ^ 3 / (e * h) := by
    have hp0 : π ≠ 0 := Real.pi_pos.ne'
    unfold e h
    first | (field_simp; ring) | field_simp
  rw [key]
  have hd : (0 : ℝ) < e * h := by unfold e h; norm_num
  have a1 : (3.1415 : ℝ) * 9.1093837111e-31 ^ 2 ≤ π * m_e ^ 2 :=
    mul_le_mul p1.le sq1 (by norm_num) Real.pi_pos.le
  have a2 : π * m_e ^ 2 ≤ (3.1416 : ℝ) * 9.1093837167e-31 ^ 2 :=
    mul_le_mul p2.le sq2 (by positivity) (by norm_num)
  have r : 2 * π * m_e ^ 2 * c ^ 3 = 2 * c ^ 3 * (π * m_e ^ 2) := by ring
  rw [r]
  constructor
  · rw [lt_div_iff₀ hd]; unfold c e h; nlinarith
  · rw [div_lt_iff₀ hd]; unfold c e h; nlinarith

/-- Measured muon lifetime (s). -/
axiom tau_mu : ℝ
/-- MuLan: τ_μ = 2.1969811(22) µs. -/
axiom tau_mu_bar : (2.1969789e-6 : ℝ) ≤ tau_mu ∧ tau_mu ≤ 2.1969833e-6

/-- `192 π³ ħ = 96 π² h` with `ħ = h/(2π)`. -/
theorem hbar_rewrite (hh : ℝ) : 192 * π ^ 3 * (hh / (2 * π)) = 96 * π ^ 2 * hh := by
  have hp0 : π ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

/-- Tree-level Fermi-theory muon lifetime `192π³ħ/(G_F² m_μ⁵) = 96π²h/(G_F² m_μ⁵)`,
with `h` converted to GeV·s by dividing by `e · 10⁹`. -/
noncomputable def tauTree : ℝ :=
  96 * π ^ 2 * (h / (e * 1e9)) / ((1.1663788e-5) ^ 2 * 0.1056583755 ^ 5)

theorem fermi_tree_outside_error_bar : tauTree < tau_mu := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hπ2 : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hlt : tauTree < 2.19e-6 := by
    unfold tauTree
    have hd : (0 : ℝ) < (1.1663788e-5) ^ 2 * 0.1056583755 ^ 5 := by norm_num
    rw [div_lt_iff₀ hd]
    unfold h e
    nlinarith
  linarith [tau_mu_bar.1]

end WikiPhysics.EffectiveFieldTheory
