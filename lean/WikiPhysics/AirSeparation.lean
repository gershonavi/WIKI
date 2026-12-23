import WikiPhysics.Basic

/-!
# Air separation — argon content of air, steelmaking oxygen, Fenske stages

* Experimental axiom: mole fraction of argon in dry air, Park et al., Metrologia 41, 387 (2004)
  (adopted in the CIPM-2007 air-density formula): x_Ar = 0.009332 ± 0.000003.
* Excluded: the older value 0.00934 (U.S. Standard Atmosphere 1976) lies outside the bar.
* Arithmetic: the argon mass fraction 0.009332·39.948/28.967 lies in [0.01286, 0.01288];
  basic-oxygen steelmaking uses ≈ 55 Nm³ O₂ per tonne of steel, i.e. 55·1.429 ≈ 78.6 kg,
  not "two tons"; the Fenske minimum number of stages for 1 ppm O₂ nitrogen and 99.5 % oxygen with
  relative volatility 4 satisfies 4¹³ < 10⁶·199 < 4¹⁴ (so about 13.8 stages).
-/

namespace WikiPhysics.AirSeparation

def parkArgon : Bar := ⟨0.009332 - 0.000003, 0.009332 + 0.000003⟩

axiom argonFraction : ℝ
axiom argon_measured : parkArgon.mem argonFraction

theorem cipm_value_within_error_bar : parkArgon.mem 0.009332 := by
  show (0.009332 - 0.000003 : ℝ) ≤ 0.009332 ∧ (0.009332 : ℝ) ≤ 0.009332 + 0.000003
  constructor <;> norm_num

theorem standard_atmosphere_1976_excluded : ¬ parkArgon.mem 0.00934 := by
  rintro ⟨_, h⟩
  have h' : (0.00934 : ℝ) ≤ 0.009332 + 0.000003 := h
  norm_num at h'

theorem argon_mass_fraction (x : ℝ) (hx : parkArgon.mem x) :
    (0.01286 : ℝ) ≤ x * 39.948 / 28.967 ∧ x * 39.948 / 28.967 ≤ (0.01288 : ℝ) := by
  obtain ⟨h1, h2⟩ := hx
  have h1' : (0.009332 - 0.000003 : ℝ) ≤ x := h1
  have h2' : x ≤ (0.009332 + 0.000003 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem bof_oxygen_mass : (55 : ℝ) * 1.429 = 78.595 := by norm_num

theorem bof_not_two_tonnes : (55 : ℝ) * 1.429 < 2000 := by norm_num

theorem fenske_bracket : (4 : ℝ) ^ 13 < 1e6 * 199 ∧ (1e6 * 199 : ℝ) < 4 ^ 14 := by
  constructor <;> norm_num

end WikiPhysics.AirSeparation
