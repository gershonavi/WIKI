import WikiPhysics.Basic

/-!
# Charged current (זרם טעון)

**Experimental axiom**: the muon lifetime, `τ_μ = 2.1969811(22) µs` (MuLan, 2013), used here with
*our* bar of ±10 %, because the prediction checked is the **tree-level** charged-current result
with `G_F` computed from `α = 1/137.035999`, `M_W = 80.3692 GeV`, `M_Z = 91.1876 GeV`
(`sin²θ_W = 1 − M_W²/M_Z²`):
`G_F = πα/(√2 M_W² sin²θ_W)` and `τ = 192π³ħ/(G_F² m_μ⁵) = 384 π ħ M_W⁴ sin⁴θ_W/(α² m_μ⁵)`.
The result, 2.354 µs, is inside our bar (`muon_lifetime_within_error_bar`) but not inside the
published one; the 7 % difference is the radiative correction `Δr ≈ 3.6 %` in `G_F` (squared).

Exact checks:
* matching the W propagator at low energy: `g²/(8M_W²) = G_F/√2` with `g = e/sin θ_W` and
  `e² = 4πα` gives `G_F = πα/(√2 M_W² sin²θ_W)`;
* the algebraic simplification of `192π³/(G_F² m⁵)` used above;
* `sin²θ_W` (on-shell) from the masses: between 0.2231 and 0.2233.
-/

namespace WikiPhysics.ChargedCurrent

open WikiPhysics Real

theorem fermi_matching (α MW s2 : ℝ) (hM : MW ≠ 0) (hs : s2 ≠ 0) :
    Real.sqrt 2 * ((4 * π * α / s2) / (8 * MW ^ 2)) = π * α / (Real.sqrt 2 * MW ^ 2 * s2) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem lifetime_simplify (α MW s2 m ħ : ℝ) (hα : α ≠ 0) (hm : m ≠ 0) (hM : MW ≠ 0) (hs : s2 ≠ 0) :
    ħ * 192 * π ^ 3 / ((π * α / (Real.sqrt 2 * MW ^ 2 * s2)) ^ 2 * m ^ 5) =
      ħ * 384 * π * MW ^ 4 * s2 ^ 2 / (α ^ 2 * m ^ 5) := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 2 * MW ^ 2 * s2) ^ 2 = 2 * MW ^ 4 * s2 ^ 2 := by
    rw [mul_pow, mul_pow, h2]; ring
  rw [div_pow, mul_pow, h3]
  field_simp
  ring

noncomputable def s2 : ℝ := 1 - 80.3692 ^ 2 / 91.1876 ^ 2

theorem s2_bounds : (0.2231:ℝ) < s2 ∧ s2 < 0.2233 := by unfold s2; constructor <;> norm_num

noncomputable def tau_tree : ℝ :=
  6.582119569e-25 * 384 * π * 80.3692 ^ 4 * s2 ^ 2 / ((1 / 137.035999) ^ 2 * 0.1056583755 ^ 5)

axiom tau_mu : ℝ
noncomputable def tau_bar : Bar := ⟨2.1969811e-6 * 0.9, 2.1969811e-6 * 1.1⟩
axiom tau_mu_bar : tau_bar.mem tau_mu

theorem muon_lifetime_within_error_bar : tau_bar.mem tau_tree := by
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  have hs := s2_bounds
  have hs2a : (0.2231:ℝ) ^ 2 < s2 ^ 2 := by nlinarith
  have hs2b : s2 ^ 2 < (0.2233:ℝ) ^ 2 := by nlinarith
  have hK : (0:ℝ) < 6.582119569e-25 * 384 * 80.3692 ^ 4 / ((1 / 137.035999) ^ 2 * 0.1056583755 ^ 5) := by
    norm_num
  have e : tau_tree = (6.582119569e-25 * 384 * 80.3692 ^ 4 / ((1 / 137.035999) ^ 2 * 0.1056583755 ^ 5)) * (π * s2 ^ 2) := by
    unfold tau_tree; ring
  have hp1 : 3.1415 * 0.2231 ^ 2 < π * s2 ^ 2 := by nlinarith
  have hp2 : π * s2 ^ 2 < 3.1416 * 0.2233 ^ 2 := by nlinarith
  simp only [tau_bar, Bar.mem]
  rw [e]
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hp1 hK]
  · nlinarith [mul_lt_mul_of_pos_left hp2 hK]

end WikiPhysics.ChargedCurrent
