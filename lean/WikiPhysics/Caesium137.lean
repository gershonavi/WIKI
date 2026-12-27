import Mathlib

/-!
# Caesium-137 — צזיום-137

* `compton`: for 661.657 keV the backscattered photon has 184.2–184.4 keV and the Compton edge is
  477.2–477.4 keV.
* `effective_half_life`: 1/(1/70 + 1/10964) is between 69.5 and 69.6 days; `equilibrium_burden` ≈ 1000 Bq.
* `half_value_layer`: ln 2/(0.110·11.35) between 0.555 and 0.556 cm of lead.
* `specific_activity`: from the measured half-life, the activity of one gram lies between 3.21 and 3.23 TBq.
* `gamma_yield_within_error_bar`: 0.9436/(1 + 0.110) agrees with the measured photon yield.
* `goiania_mass`: 50 TBq is 15–16 g.

Two experimental axioms, both with published DDEP bars: T½ = 30.018 ± 0.022 a and I_γ = 0.8499 ± 0.0020.
The β branch 0.9436 and the conversion coefficient 0.110 (from memory) are inputs without bars.
`older_value_not_excluded` records that 30.05 is 1.5 bars from the new half-life.
-/

namespace WikiPhysics.Caesium137

noncomputable section

open Real

theorem compton :
    (184.2 : ℝ) < 661.657 / (1 + 2 * 661.657 / 510.999) ∧
      661.657 / (1 + 2 * 661.657 / 510.999) < (184.4 : ℝ) ∧
      (477.2 : ℝ) < 661.657 - 661.657 / (1 + 2 * 661.657 / 510.999) ∧
      661.657 - 661.657 / (1 + 2 * 661.657 / 510.999) < (477.4 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem effective_half_life :
    (69.5 : ℝ) < 1 / (1 / 70 + 1 / 10964) ∧ 1 / (1 / 70 + 1 / 10964) < (69.6 : ℝ) := by
  constructor <;> norm_num

theorem equilibrium_burden :
    (1000 : ℝ) < 10 * 69.556 / Real.log 2 ∧ 10 * 69.556 / Real.log 2 < 1010 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have p : (0 : ℝ) < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem half_value_layer :
    (0.555 : ℝ) < Real.log 2 / (0.110 * 11.35) ∧ Real.log 2 / (0.110 * 11.35) < 0.556 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- half-life in years -/
axiom Thalf : ℝ
/-- DDEP re-evaluation: 30.018 ± 0.022 a -/
axiom Thalf_bar : |Thalf - 30.018| ≤ 0.022

/-- activity of one gram, in Bq -/
def activity : ℝ := Real.log 2 * (6.02214076e23 / 136.907) / (Thalf * 3.15569e7)

theorem specific_activity : (3.21e12 : ℝ) < activity ∧ activity < 3.23e12 := by
  have h := abs_le.mp Thalf_bar
  have l : (29.996 : ℝ) ≤ Thalf := by linarith [h.1]
  have u : Thalf ≤ (30.040 : ℝ) := by linarith [h.2]
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have p : (0 : ℝ) < Thalf * 3.15569e7 := by linarith
  unfold activity
  constructor
  · rw [lt_div_iff₀ p]
    have e1 : (3.21e12 : ℝ) * (Thalf * 3.15569e7) ≤ 3.21e12 * (30.040 * 3.15569e7) := by linarith
    have e2 : (0.6931471803 : ℝ) * (6.02214076e23 / 136.907) < Real.log 2 * (6.02214076e23 / 136.907) :=
      mul_lt_mul_of_pos_right a (by norm_num)
    have e3 : (3.21e12 : ℝ) * (30.040 * 3.15569e7) < 0.6931471803 * (6.02214076e23 / 136.907) := by norm_num
    linarith
  · rw [div_lt_iff₀ p]
    have e1 : (3.23e12 : ℝ) * (29.996 * 3.15569e7) ≤ 3.23e12 * (Thalf * 3.15569e7) := by linarith
    have e2 : Real.log 2 * (6.02214076e23 / 136.907) < (0.6931471808 : ℝ) * (6.02214076e23 / 136.907) :=
      mul_lt_mul_of_pos_right b (by norm_num)
    have e3 : (0.6931471808 : ℝ) * (6.02214076e23 / 136.907) < 3.23e12 * (29.996 * 3.15569e7) := by norm_num
    linarith

theorem older_value_not_excluded : |(30.05 : ℝ) - 30.018| < 1.5 * 0.022 := by
  rw [abs_lt]; constructor <;> norm_num

theorem goiania_mass : (15 : ℝ) < 50e12 / activity ∧ 50e12 / activity < 16 := by
  obtain ⟨a, b⟩ := specific_activity
  have p : (0 : ℝ) < activity := by linarith
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

/-- photons of 662 keV per decay -/
axiom Igamma : ℝ
/-- DDEP: 0.8499 ± 0.0020 -/
axiom Igamma_bar : |Igamma - 0.8499| ≤ 0.0020

theorem gamma_yield_within_error_bar : |(0.9436 : ℝ) / (1 + 0.110) - 0.8499| ≤ 0.0020 := by
  rw [abs_le]; constructor <;> norm_num

/-- without internal conversion the yield would equal the β branch; this is excluded -/
theorem no_conversion_excluded : Igamma ≠ 0.9436 := by
  intro h
  have b := (abs_le.mp Igamma_bar).2
  rw [h] at b
  norm_num at b

end

end WikiPhysics.Caesium137
