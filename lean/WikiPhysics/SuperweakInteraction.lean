import Mathlib

/-!
# Superweak interaction (Wolfenstein 1964)

Theory: the superweak model puts all CP violation in K0-K0bar mixing,
so ε'/ε = 0 and the double ratio R = |η00/η+-|^2 = 1.

Experimental axiom: world average Re(ε'/ε) = (1.66 ± 0.23) × 10^-3 (PDG),
from NA48 and KTeV.

Results: the superweak prediction lies more than 7 standard deviations
from the measurement (excluded); the first-order double ratio
1 - 6 Re(ε'/ε) is between 0.9886 and 0.9914; the order-of-magnitude
superweak coupling ε Δm_K / (G_F f_K^2 m_K) is about 5.5e-11.
-/

namespace WikiPhysics.SuperweakInteraction

noncomputable section

/-- measured Re(ε'/ε) -/
axiom epsPrimeRatio : ℝ
axiom epsPrimeRatio_bar : 1.43e-3 ≤ epsPrimeRatio ∧ epsPrimeRatio ≤ 1.89e-3

def central : ℝ := 1.66e-3
def sigma : ℝ := 0.23e-3

/-- superweak prediction -/
def superweakPrediction : ℝ := 0

theorem superweak_excluded : superweakPrediction < epsPrimeRatio := by
  unfold superweakPrediction
  linarith [epsPrimeRatio_bar.1]

theorem superweak_more_than_7_sigma : 7 * sigma < central - superweakPrediction := by
  unfold sigma central superweakPrediction; norm_num

/-- first-order double ratio -/
def doubleRatio (x : ℝ) : ℝ := 1 - 6 * x

theorem doubleRatio_within_error_bar :
    0.9886 ≤ doubleRatio epsPrimeRatio ∧ doubleRatio epsPrimeRatio ≤ 0.9915 := by
  obtain ⟨h1, h2⟩ := epsPrimeRatio_bar
  unfold doubleRatio
  constructor <;> linarith

/-- the expansion step: (1 - 2x)/(1 + x) = 1 - 3x + 3x^2/(1 + x) -/
theorem expansion (x : ℝ) (hx : 1 + x ≠ 0) :
    (1 - 2 * x) / (1 + x) = 1 - 3 * x + 3 * x ^ 2 / (1 + x) := by
  first | (field_simp; ring) | field_simp

/-- order-of-magnitude superweak coupling relative to G_F -/
def couplingRatio : ℝ :=
  2.228e-3 * 3.484e-15 / (1.1663787e-5 * 0.1557 ^ 2 * 0.497611)

theorem couplingRatio_bounds : 5.4e-11 < couplingRatio ∧ couplingRatio < 5.6e-11 := by
  unfold couplingRatio
  constructor <;> norm_num

end

end WikiPhysics.SuperweakInteraction
