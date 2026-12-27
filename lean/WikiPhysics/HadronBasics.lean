import Mathlib

/-!
# Hadron — האדרון

Masses in MeV.

* `charges`: uud, udd, u d̄.
* `quark_mass_share`: (2·2.16 + 4.70)/938.27 is between 0.9 % and 1 %.
* `omega_within_error_bar`: equal spacing, Ξ* + (Ξ* − Δ)/2 = 1684, agrees with the measured Ω⁻ mass (axiom:
  1672.45 ± 0.29, published bar) within 15 MeV. The 15 MeV is OUR bar: about 5 % of the mass differences, the expected
  size of second-order symmetry breaking.
* `omega_exact_spacing_excluded`: the rule is not exact: the difference exceeds 10 MeV.
* `colour_pigeonhole`: three quarks in the same spin-space state need three different values of an extra label, so a label
  with two values does not suffice (no injective map Fin 3 → Fin 2).
* `regge`: successive differences of M² for ρ, a₂, ρ₃, a₄ lie between 1.0 and 1.15 GeV²; tension 0.17–0.18 GeV².
* `lifetime`, `confinement_energy`: the remaining numbers.
* `ratio_R`: 3·Σe_q² for three, four and five quark flavours.
* `moment_ratio`: in the quark model μ_n/μ_p = −2/3; `moments_within_error_bar`: the measured ratio (axiom −0.68498, OUR bar ±0.00001;
* literature value rounded) agrees within 0.02, i.e. about 3 %; `moment_ratio_not_exact`: the simple model is not exact.
* `antiproton_threshold`: (E+m)² − (E² − m²) = (4m)² gives E = 7m; `flavour_count`, `pion_range`: the remaining numbers.
-/

namespace WikiPhysics.HadronBasics

theorem charges : (2 / 3 + 2 / 3 - 1 / 3 : ℚ) = 1 ∧ (2 / 3 - 1 / 3 - 1 / 3 : ℚ) = 0 ∧ (2 / 3 + 1 / 3 : ℚ) = 1 := by
  norm_num

theorem colour_pigeonhole : ¬ ∃ f : Fin 3 → Fin 2, Function.Injective f := by
  rintro ⟨f, hf⟩
  have h := Fintype.card_le_of_injective f hf
  simp at h

noncomputable section

theorem quark_mass_share : (0.009 : ℝ) < (2 * 2.16 + 4.70) / 938.27 ∧ (2 * 2.16 + 4.70 : ℝ) / 938.27 < 0.01 := by
  norm_num

/-- measured mass of the Ω⁻ -/
axiom omegaMass : ℝ
axiom omegaMass_bar : |omegaMass - 1672.45| ≤ 0.29

/-- equal-spacing prediction from Δ (1232) and Ξ* (1533.4) -/
def omegaPrediction : ℝ := 1533.4 + (1533.4 - 1232) / 2

theorem omega_within_error_bar : |omegaPrediction - omegaMass| ≤ 15 := by
  have h := abs_le.mp omegaMass_bar
  unfold omegaPrediction
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem omega_exact_spacing_excluded : 10 < |omegaPrediction - omegaMass| := by
  have h := abs_le.mp omegaMass_bar
  unfold omegaPrediction
  rw [lt_abs]
  left
  linarith [h.2]

theorem regge :
    (1.0 : ℝ) < 1.318 ^ 2 - 0.775 ^ 2 ∧ (1.318 : ℝ) ^ 2 - 0.775 ^ 2 < 1.15 ∧
      (1.0 : ℝ) < 1.689 ^ 2 - 1.318 ^ 2 ∧ (1.689 : ℝ) ^ 2 - 1.318 ^ 2 < 1.15 ∧
      (1.0 : ℝ) < 1.967 ^ 2 - 1.689 ^ 2 ∧ (1.967 : ℝ) ^ 2 - 1.689 ^ 2 < 1.15 := by norm_num

theorem tension : (0.173 : ℝ) < 1.09 / (2 * Real.pi) ∧ 1.09 / (2 * Real.pi) < 0.174 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem lifetime : (4.4e-24 : ℝ) < 6.582e-22 / 149.1 ∧ (6.582e-22 : ℝ) / 149.1 < 4.42e-24 := by
  constructor <;> norm_num

theorem confinement_energy : (234 : ℝ) < 197.327 / 0.84 ∧ (197.327 : ℝ) / 0.84 < 235 := by norm_num

theorem ratio_R : (3 : ℚ) * ((2 / 3) ^ 2 + (1 / 3) ^ 2 + (1 / 3) ^ 2) = 2 ∧
    (3 : ℚ) * (2 * (2 / 3) ^ 2 + 2 * (1 / 3) ^ 2) = 10 / 3 ∧ (3 : ℚ) * (2 * (2 / 3) ^ 2 + 3 * (1 / 3) ^ 2) = 11 / 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem moment_ratio (d : ℝ) (hd : d ≠ 0) : (4 / 3 * d - 1 / 3 * (-2 * d)) / (4 / 3 * (-2 * d) - 1 / 3 * d) = -2 / 3 := by
  have h1 : 4 / 3 * d - 1 / 3 * (-2 * d) = 2 * d := by ring
  have h2 : 4 / 3 * (-2 * d) - 1 / 3 * d = -3 * d := by ring
  rw [h1, h2, div_eq_div_iff (mul_ne_zero (by norm_num) hd) (by norm_num)]
  ring

axiom momentRatio : ℝ
axiom momentRatio_bar : |momentRatio - (-0.68498)| ≤ 0.00001

theorem moments_within_error_bar : |(-2 / 3 : ℝ) - momentRatio| ≤ 0.02 := by
  have h := abs_le.mp momentRatio_bar
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem moment_ratio_not_exact : 0.018 < |(-2 / 3 : ℝ) - momentRatio| := by
  have h := abs_le.mp momentRatio_bar
  rw [lt_abs]; left; linarith [h.2]

theorem antiproton_threshold (E m : ℝ) (hm : m ≠ 0) (h : (E + m) ^ 2 - (E ^ 2 - m ^ 2) = (4 * m) ^ 2) : E = 7 * m := by
  have h1 : (2 * m) * E = (2 * m) * (7 * m) := by linear_combination h
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hm) h1

theorem flavour_count : Nat.choose 5 3 = 10 ∧ 10 + 8 + 8 + 1 = 3 ^ 3 := by decide

theorem pion_range : (1.40 : ℝ) < 197 / 140 ∧ (197 : ℝ) / 140 < 1.41 := by constructor <;> norm_num

end

end WikiPhysics.HadronBasics
