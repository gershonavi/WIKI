import WikiPhysics.Basic

/-!
# Decay width (רוחב התפרקות)

Experimental axiom: the number of light neutrino species from the invisible width of the
Z boson at LEP (ALEPH, DELPHI, L3, OPAL, SLD, Physics Reports 427 (2006) 257):
`N_ν = 2.9963 ± 0.0074`.
Theory: the Standard Model with three generations, `N_ν = 3`, lies inside the bar; two or
four light neutrinos are excluded.

Exact statements and arithmetic:
* the Breit–Wigner line `1/((E − M)² + Γ²/4)` falls to half its maximum at `E = M ± Γ/2`,
  so `Γ` is the full width at half maximum;
* partial widths add up: branching ratios `Γ_i/Γ` sum to 1;
* the Z lifetime `τ = ħ/Γ` with `Γ_Z = 2.4955 GeV` and `ħ = h/(2π e) × 10⁻⁹ GeV s`
  is between `2.637 × 10⁻²⁵` and `2.638 × 10⁻²⁵ s`.
-/

namespace WikiPhysics.DecayWidth

open WikiPhysics Real

/-- Breit–Wigner: value at `E = M + Γ/2` is half of the peak value `4/Γ²`. -/
theorem half_maximum (Γ : ℝ) (hΓ : Γ ≠ 0) :
    1 / ((Γ / 2) ^ 2 + Γ ^ 2 / 4) = (1 / 2) * (1 / (0 ^ 2 + Γ ^ 2 / 4)) := by
  field_simp
  ring

theorem branching_sum (Γ1 Γ2 Γ3 : ℝ) (h : Γ1 + Γ2 + Γ3 ≠ 0) :
    Γ1 / (Γ1 + Γ2 + Γ3) + Γ2 / (Γ1 + Γ2 + Γ3) + Γ3 / (Γ1 + Γ2 + Γ3) = 1 := by
  field_simp

axiom Nnu : ℝ
axiom Nnu_bar : (2.9963 - 0.0074:ℝ) ≤ Nnu ∧ Nnu ≤ 2.9963 + 0.0074

def Nnu_bar_def : Bar := pm 2.9963 0.0074

theorem three_within_error_bar : Nnu_bar_def.mem 3 := by
  unfold Nnu_bar_def; simp only [pm]; constructor <;> norm_num

theorem two_outside_error_bar : ¬ Nnu_bar_def.mem 2 := by
  unfold Nnu_bar_def; intro hm; have := hm.1; norm_num at this

theorem four_outside_error_bar : ¬ Nnu_bar_def.mem 4 := by
  unfold Nnu_bar_def; intro hm; have := hm.2; norm_num at this

/-- `ħ` in GeV·s. -/
noncomputable def hbarGeV : ℝ := h / (2 * π * e * 1e9)

noncomputable def tauZ : ℝ := hbarGeV / 2.4955

theorem tauZ_value : (2.637e-25:ℝ) < tauZ ∧ tauZ < 2.638e-25 := by
  unfold tauZ hbarGeV h e
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0:ℝ) < 2 * π * 1.602176634e-19 * 1e9 := by positivity
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.DecayWidth
