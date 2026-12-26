import Mathlib

/-!
# Milliweak interaction

Theory: a CP-violating part of relative size η in the weak interaction gives
|ε| ~ η/√2, so η ~ 3.2e-3, and a neutron EDM d_n ~ e G_F m_n η.

Experimental axiom: neutron EDM, PSI 2020,
d_n = (0.0 ± 1.1 stat ± 0.2 sys) × 1e-26 e·cm. The bar below is the
1σ statistical and systematic errors added in quadrature
(1.12e-26, rounded up to 1.2e-26; this rounding is ours).

Results: the dimensional milliweak estimate (about 2.2e-22 e·cm) and the
suppressed literature estimate (1e-24 e·cm) are both excluded; a superweak
value of 1e-29 e·cm is inside the bar.
-/

namespace WikiPhysics.MilliweakInteraction

noncomputable section

/-- measured neutron EDM in e·cm -/
axiom dn : ℝ
axiom dn_bar : -1.2e-26 ≤ dn ∧ dn ≤ 1.2e-26

/-- G_F m_n converted to cm: 1.1663787e-5 GeV^-2 × 0.93957 GeV × 1.97327e-14 cm/GeV^-1 -/
def GFmn_cm : ℝ := 1.1663787e-5 * 0.93957 * 1.97327e-14

def dimensionalEstimate (eta : ℝ) : ℝ := GFmn_cm * eta

theorem estimate_value : 2.1e-22 < dimensionalEstimate 1e-3 ∧ dimensionalEstimate 1e-3 < 2.2e-22 := by
  unfold dimensionalEstimate GFmn_cm; constructor <;> norm_num

theorem milliweak_dimensional_excluded : dn < dimensionalEstimate 1e-3 := by
  have := estimate_value.1
  linarith [dn_bar.2]

theorem milliweak_suppressed_excluded : dn < 1e-24 := by
  linarith [dn_bar.2]

/-- 1e-24 is more than 80 combined standard deviations from zero -/
theorem suppressed_sigma : 80 * 1.12e-26 < (1e-24 : ℝ) := by norm_num

theorem superweak_within_error_bar : -1.2e-26 ≤ (1e-29 : ℝ) ∧ (1e-29 : ℝ) ≤ 1.2e-26 := by
  constructor <;> norm_num

/-- the combined error: sqrt(1.1^2 + 0.2^2) < 1.12 -/
theorem combined_error : Real.sqrt (1.1 ^ 2 + 0.2 ^ 2) < 1.12 := by
  rw [show (1.12 : ℝ) = Real.sqrt (1.12 ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- η needed to explain |ε| = 2.228e-3 with |ε| = η/√2: between 3.1e-3 and 3.2e-3 -/
theorem eta_needed : 3.1e-3 < Real.sqrt 2 * 2.228e-3 ∧ Real.sqrt 2 * 2.228e-3 < 3.2e-3 := by
  have h1 : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [show (1.414 : ℝ) = Real.sqrt (1.414 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 1.415 := by
    rw [show (1.415 : ℝ) = Real.sqrt (1.415 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> nlinarith

end

end WikiPhysics.MilliweakInteraction
