import WikiPhysics.Basic

/-!
# Nuclear quadrupole resonance (תהודה קוודרופולית גרעינית)

Exact statements:
* `spin32_diag`, `spin32_eigen`: for I = 3/2 the diagonal elements are ±3 and the eigenvalues of the 2 x 2 block satisfy
  `E² = 9 + 3 η²`; `spin32_freq`: hence `ν² = (C/2)² (1 + η²/3)`;
* `spin1_lines`: ν₊ - ν₋ = Cη/2 and ν₊ + ν₋ = 3C/2; `spin52_ratio`: 12 : 6 = 2;
* `nitrite`: 4.64 - 3.60 = 1.04, C = 5.49, η = 0.38;
* `libration`: average drop of 1.32 % means ⟨θ²⟩ = 0.0088.

Experiment (axioms): two pairs of ³⁵Cl and ³⁷Cl frequencies in dimethyl tetrachloroterephthalate at 77 K
(37.783 / 29.778 and 37.462 / 29.525 MHz, looked up). The bars ±0.002 MHz are **ours**.
* `isotope_ratio_within_error_bar`: both ratios lie within 1.2686 - 1.2690, around the ratio 1.2688 of the nuclear moments;
* `sites_outside_error_bar`: the two sites themselves differ, by more than the bars.
Sodium nitrite lines and the atomic value 110 MHz are from memory.
-/

namespace WikiPhysics.NuclearQuadrupoleResonance

noncomputable section

theorem spin32_diag : 3 * ((3 : ℝ) / 2) ^ 2 - 3 / 2 * (3 / 2 + 1) = 3 ∧ 3 * ((1 : ℝ) / 2) ^ 2 - 3 / 2 * (3 / 2 + 1) = -3 := by
  constructor <;> norm_num

/-- characteristic equation of [[3, s η], [s η, -3]] with s² = 3 -/
theorem spin32_eigen (E η s : ℝ) (hs : s ^ 2 = 3) (h : (3 - E) * (-3 - E) - (s * η) ^ 2 = 0) :
    E ^ 2 = 9 + 3 * η ^ 2 := by
  have : (s * η) ^ 2 = 3 * η ^ 2 := by rw [mul_pow, hs]
  rw [this] at h
  linarith [h, (by ring : (3 - E) * (-3 - E) = E ^ 2 - 9)]

theorem spin32_freq (C η E ν : ℝ) (hE : E ^ 2 = 9 + 3 * η ^ 2) (h : ν = C / 12 * (2 * E)) :
    ν ^ 2 = (C / 2) ^ 2 * (1 + η ^ 2 / 3) := by
  have : ν ^ 2 = C ^ 2 / 36 * E ^ 2 := by rw [h]; ring
  rw [this, hE]
  ring

theorem spin1_lines (C η : ℝ) :
    C / 4 * (3 + η) - C / 4 * (3 - η) = C * η / 2 ∧ C / 4 * (3 + η) + C / 4 * (3 - η) = 3 * C / 2 := by
  constructor <;> ring

theorem spin52_ratio : (3 * ((5 : ℝ) / 2) ^ 2 - 35 / 4 = 10) ∧ (3 * ((3 : ℝ) / 2) ^ 2 - 35 / 4 = -2) ∧
    (3 * ((1 : ℝ) / 2) ^ 2 - 35 / 4 = -8) ∧ ((10 : ℝ) - (-2)) = 2 * (-2 - (-8)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem nitrite : (4.64 : ℝ) - 3.60 = 1.04 ∧ |(4.64 + 3.60 : ℝ) * 2 / 3 - 5.49| < 0.01 ∧
    |2 * 1.04 / (5.49 : ℝ) - 0.38| < 0.002 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> · rw [abs_lt]; constructor <;> norm_num

theorem libration : |(2 : ℝ) / 3 * ((34.7452 - 34.2869) / 34.7452) - 0.0088| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

/-- population excess h ν / (k T) at 34.2869 MHz and 293 K -/
theorem population : (5.6e-6 : ℝ) < WikiPhysics.h * 34.2869e6 / (WikiPhysics.kB * 293) ∧
    WikiPhysics.h * 34.2869e6 / (WikiPhysics.kB * 293) < (5.63e-6 : ℝ) := by
  unfold WikiPhysics.h WikiPhysics.kB
  constructor <;> norm_num

/-! ## Two isotopes of chlorine -/

axiom a35 : ℝ
axiom a35_bar : (pm 37.783 0.002).mem a35
axiom a37 : ℝ
axiom a37_bar : (pm 29.778 0.002).mem a37
axiom b35 : ℝ
axiom b35_bar : (pm 37.462 0.002).mem b35
axiom b37 : ℝ
axiom b37_bar : (pm 29.525 0.002).mem b37

theorem isotope_ratio_within_error_bar :
    1.2686 * a37 < a35 ∧ a35 < 1.2690 * a37 ∧ 1.2686 * b37 < b35 ∧ b35 < 1.2690 * b37 := by
  have h1 : (37.783 - 0.002 : ℝ) ≤ a35 := a35_bar.1
  have h2 : a35 ≤ (37.783 + 0.002 : ℝ) := a35_bar.2
  have h3 : (29.778 - 0.002 : ℝ) ≤ a37 := a37_bar.1
  have h4 : a37 ≤ (29.778 + 0.002 : ℝ) := a37_bar.2
  have h5 : (37.462 - 0.002 : ℝ) ≤ b35 := b35_bar.1
  have h6 : b35 ≤ (37.462 + 0.002 : ℝ) := b35_bar.2
  have h7 : (29.525 - 0.002 : ℝ) ≤ b37 := b37_bar.1
  have h8 : b37 ≤ (29.525 + 0.002 : ℝ) := b37_bar.2
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem sites_outside_error_bar : b35 + 0.3 < a35 := by
  have h1 : (37.783 - 0.002 : ℝ) ≤ a35 := a35_bar.1
  have h6 : b35 ≤ (37.462 + 0.002 : ℝ) := b35_bar.2
  norm_num at h1 h6
  linarith

end

end WikiPhysics.NuclearQuadrupoleResonance
