import WikiPhysics.Basic

/-!
# Angular momentum coupling — LS/jj counting, Landé factors, and the sodium 3p lifetimes

* Experimental axioms: lifetimes of the sodium 3p fine-structure levels (as compiled by Steck,
  "Sodium D Line Data"): τ(3p ²P₁/₂) = 16.299 ± 0.021 ns, τ(3p ²P₃/₂) = 16.2492 ± 0.0077 ns.
* Test: coupling l = 1 with s = 1/2 leaves the radial matrix element common to both levels, and
  the Clebsch–Gordan sum rule makes the total decay strength of every sublevel to 3s the same;
  the only difference in the decay rates is the ν³ factor. Hence τ₁/₂/τ₃/₂ = (ν_D2/ν_D1)³ with
  ν_D1 = 16956.170 cm⁻¹, ν_D2 = 16973.366 cm⁻¹, i.e. 1.003045. This lies inside the range allowed
  by the two bars (`within_error_bar`), and equal lifetimes are excluded (τ₁/₂ > τ₃/₂ for all values
  in the bars). The test is weak: the bars allow the ratio from 1.0013 to 1.0048.
* Theory (arithmetic): state counting 6 = 2 + 4 for p ⊗ ½, 9 = 1 + 3 + 5 for p ⊗ p, the 15 states of
  np² in LS and jj coupling; L·S for ²P; Landé g = 4/3 and 2/3; the interval rule.
-/

namespace WikiPhysics.AngularMomentumCoupling

def tauHalf : Bar := ⟨16.299 - 0.021, 16.299 + 0.021⟩
def tauThreeHalf : Bar := ⟨16.2492 - 0.0077, 16.2492 + 0.0077⟩

axiom tau1 : ℝ
axiom tau1_measured : tauHalf.mem tau1
axiom tau3 : ℝ
axiom tau3_measured : tauThreeHalf.mem tau3

/-- The ν³ ratio lies between the smallest and largest lifetime ratios allowed by the bars. -/
theorem within_error_bar :
    (16.299 - 0.021) / (16.2492 + 0.0077) ≤ ((16973.366 : ℝ) / 16956.170)^3 ∧
    ((16973.366 : ℝ) / 16956.170)^3 ≤ (16.299 + 0.021) / (16.2492 - 0.0077) := by
  constructor <;> norm_num

/-- Equal lifetimes are excluded: every value in the first bar exceeds every value in the second. -/
theorem equal_lifetimes_excluded (a b : ℝ) (ha : tauHalf.mem a) (hb : tauThreeHalf.mem b) :
    b < a := by
  obtain ⟨h1, _⟩ := ha
  obtain ⟨_, h2⟩ := hb
  have h1' : (16.299 - 0.021 : ℝ) ≤ a := h1
  have h2' : b ≤ (16.2492 + 0.0077 : ℝ) := h2
  linarith

/-- Counting: (2l+1)(2s+1) = Σ (2j+1). -/
theorem p_times_half : 3 * 2 = 2 + 4 := by norm_num
theorem p_times_p : 3 * 3 = 1 + 3 + 5 := by norm_num

/-- np²: LS terms ¹S + ³P + ¹D = 1 + 9 + 5; jj: (½,½)₀ + (½,3/2)₁,₂ + (3/2,3/2)₀,₂ = 1 + 8 + 6;
both equal C(6,2) = 15. -/
theorem np2_states : 1 + 3 * 3 + 5 = 15 ∧ 1 + (3 + 5) + (1 + 5) = 15 ∧ Nat.choose 6 2 = 15 := by
  decide

/-- L·S = [J(J+1) − L(L+1) − S(S+1)]/2 for L = 1, S = 1/2. -/
theorem ls_dot (J : ℝ) : (J * (J + 1) - 1 * 2 - (1/2) * (3/2)) / 2 = (J * (J + 1) - 11/4) / 2 := by
  ring

theorem ls_values : ((3/2 : ℝ) * (5/2) - 11/4) / 2 = 1/2 ∧ ((1/2 : ℝ) * (3/2) - 11/4) / 2 = -1 := by
  norm_num

/-- Landé g_J = 1 + [J(J+1) + S(S+1) − L(L+1)] / (2J(J+1)). -/
theorem lande_P32 : (1 : ℝ) + ((3/2) * (5/2) + (1/2) * (3/2) - 1 * 2) / (2 * ((3/2) * (5/2))) = 4/3 := by
  norm_num

theorem lande_P12 : (1 : ℝ) + ((1/2) * (3/2) + (1/2) * (3/2) - 1 * 2) / (2 * ((1/2) * (3/2))) = 2/3 := by
  norm_num

/-- Landé interval rule: E(J) − E(J−1) ∝ J(J+1) − (J−1)J = 2J. -/
theorem interval_rule (J : ℝ) : J * (J + 1) - (J - 1) * J = 2 * J := by ring

end WikiPhysics.AngularMomentumCoupling
