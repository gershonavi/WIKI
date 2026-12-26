import Mathlib

/-!
# Balmer decrement

Theory: the line ratio is (α_eff(Hα)/α_eff(Hβ)) · (λ_Hβ/λ_Hα); the colour excess is
E(B-V) = 2.5/(k(Hβ) - k(Hα)) · log10(R_obs/R_0).

Inputs: Case B effective recombination coefficients at 10^4 K (Storey & Hummer 1995),
Cardelli-Clayton-Mathis k values with R_V = 3.1.

No experimental axiom: the inputs are tabulated theory values, and the checks
below are arithmetic consequences of the formulas. The base-10 powers in the
dust correction are checked only through their stated decimal values (2.19, 3.07).
-/

namespace WikiPhysics.BalmerDecrement

noncomputable section

def alphaHa : ℝ := 1.17e-13
def alphaHb : ℝ := 3.03e-14
def lamHa : ℝ := 656.28
def lamHb : ℝ := 486.13

/-- intrinsic Hα/Hβ ratio from recombination theory -/
def intrinsicRatio : ℝ := alphaHa / alphaHb * (lamHb / lamHa)

theorem intrinsic_ratio_bounds : 2.85 < intrinsicRatio ∧ intrinsicRatio < 2.87 := by
  unfold intrinsicRatio alphaHa alphaHb lamHa lamHb
  constructor <;> norm_num

def kHa : ℝ := 2.53
def kHb : ℝ := 3.61

/-- coefficient in E(B-V) = C · log10(R_obs / 2.86) -/
def coeff : ℝ := 2.5 / (kHb - kHa)

theorem coeff_bounds : 2.31 < coeff ∧ coeff < 2.32 := by
  unfold coeff kHa kHb
  constructor <;> norm_num

/-- dust reddens: since k(Hα) < k(Hβ), positive extinction raises the observed ratio
(stated for the exponent, independent of the base) -/
theorem reddening_raises_ratio (E : ℝ) (hE : 0 < E) : 0 < 0.4 * (kHb - kHa) * E := by
  unfold kHa kHb
  have h : (0.4 : ℝ) * (3.61 - 2.53) = 0.432 := by norm_num
  rw [h]
  linarith

/-- consistency of the worked example: 4.0 × 2.19 / 3.07 ≈ 2.86 -/
theorem example_closes : (2.84 : ℝ) < 4.0 * 2.19 / 3.07 ∧ (4.0 : ℝ) * 2.19 / 3.07 < 2.87 := by
  constructor <;> norm_num

/-- A_V = R_V E(B-V) for the example: 3.1 × 0.337 ≈ 1.05 -/
theorem AV_example : 1.04 < (3.1 : ℝ) * 0.337 ∧ (3.1 : ℝ) * 0.337 < 1.05 := by
  constructor <;> norm_num

end

end WikiPhysics.BalmerDecrement
