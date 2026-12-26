import WikiPhysics.Basic

/-!
# Humphreys series (סדרת המפריס)

Theory: `1/λ = R_M (1/6² − 1/n²)`, with the reduced-mass Rydberg constant
`R_M = R_∞/(1 + mₑ/M)`. Inputs taken as given numbers (CODATA 2022):
`R_∞ = 10 973 731.568157 m⁻¹`, `m_p/mₑ = 1836.152673426`, `m_d/mₑ = 3670.482967655`.

What is checked here:
* `RH_value`: `R_H ∈ (10 967 758.3, 10 967 758.4)` m⁻¹.
* `series_limit`: `λ_∞ = 36/R_H ∈ (3.2823, 3.2824)` μm.
* `hu_alpha`: n = 7 → 6, `λ ∈ (12.3719, 12.3720)` μm; `hu_beta` (n = 8): (7.5025, 7.5026) μm;
  `hu_gamma` (n = 9): (5.9082, 5.9083) μm.
* `hu_alpha_infinite_mass`: with `R_∞` instead of `R_H`, `λ ∈ (12.3651, 12.3653)` μm.
* `hu_alpha_deuterium`: with `R_D`, `λ ∈ (12.3685, 12.3686)` μm (isotope shift ≈ 3.4 nm).
* Experimental axiom: the Hu α line (H I 7–6) observed at 12.372 μm (vacuum); the value is
  quoted from memory from mid-infrared line lists, and the bar ± 0.001 μm is ours.
  `hu_alpha_within_error_bar`: the reduced-mass formula falls inside the bar;
  `infinite_mass_outside_error_bar`: the formula without the reduced-mass correction falls
  outside; `deuterium_outside_error_bar`: so does the deuterium line.

Not checked: fine structure and the Lamb shift (relative size ~10⁻⁵, below the bar).
-/

namespace WikiPhysics.HumphreysSeries

open WikiPhysics

def Rinf : ℝ := 10973731.568157
def mpme : ℝ := 1836.152673426
def mdme : ℝ := 3670.482967655

noncomputable def RH : ℝ := Rinf / (1 + 1 / mpme)
noncomputable def RD : ℝ := Rinf / (1 + 1 / mdme)

/-- Wavelength in μm of the line n → 6 for the Rydberg constant `R` (m⁻¹). -/
noncomputable def lam (R : ℝ) (n : ℝ) : ℝ := 1e6 / (R * (1 / 36 - 1 / n ^ 2))

theorem RH_value : (10967758.3 : ℝ) < RH ∧ RH < 10967758.4 := by
  unfold RH Rinf mpme; constructor <;> norm_num

theorem series_limit : (3.2823 : ℝ) < 36 / RH * 1e6 ∧ 36 / RH * 1e6 < 3.2824 := by
  unfold RH Rinf mpme; constructor <;> norm_num

theorem hu_alpha : (12.3719 : ℝ) < lam RH 7 ∧ lam RH 7 < 12.3720 := by
  unfold lam RH Rinf mpme; constructor <;> norm_num

theorem hu_beta : (7.5025 : ℝ) < lam RH 8 ∧ lam RH 8 < 7.5026 := by
  unfold lam RH Rinf mpme; constructor <;> norm_num

theorem hu_gamma : (5.9082 : ℝ) < lam RH 9 ∧ lam RH 9 < 5.9083 := by
  unfold lam RH Rinf mpme; constructor <;> norm_num

theorem hu_alpha_infinite_mass : (12.3651 : ℝ) < lam Rinf 7 ∧ lam Rinf 7 < 12.3653 := by
  unfold lam Rinf; constructor <;> norm_num

theorem hu_alpha_deuterium : (12.3685 : ℝ) < lam RD 7 ∧ lam RD 7 < 12.3686 := by
  unfold lam RD Rinf mdme; constructor <;> norm_num

/-- Observed Hu α (μm, vacuum): 12.372 ± 0.001 (bar ours). -/
def huAlphaBar : Bar := pm 12.372 0.001
axiom huAlphaMeas : ℝ
axiom huAlphaMeas_bar : huAlphaBar.mem huAlphaMeas

theorem hu_alpha_within_error_bar : huAlphaBar.mem (lam RH 7) := by
  obtain ⟨l, u⟩ := hu_alpha
  show (12.372 - 0.001 : ℝ) ≤ lam RH 7 ∧ lam RH 7 ≤ 12.372 + 0.001
  constructor <;> norm_num <;> linarith

theorem infinite_mass_outside_error_bar : ¬ huAlphaBar.mem (lam Rinf 7) := by
  obtain ⟨l, u⟩ := hu_alpha_infinite_mass
  show ¬ ((12.372 - 0.001 : ℝ) ≤ lam Rinf 7 ∧ lam Rinf 7 ≤ 12.372 + 0.001)
  rintro ⟨a, b⟩
  norm_num at a
  linarith

theorem deuterium_outside_error_bar : ¬ huAlphaBar.mem (lam RD 7) := by
  obtain ⟨l, u⟩ := hu_alpha_deuterium
  show ¬ ((12.372 - 0.001 : ℝ) ≤ lam RD 7 ∧ lam RD 7 ≤ 12.372 + 0.001)
  rintro ⟨a, b⟩
  norm_num at a
  linarith

end WikiPhysics.HumphreysSeries
