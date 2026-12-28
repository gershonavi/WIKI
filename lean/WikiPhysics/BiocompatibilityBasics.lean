import Mathlib

/-!
# Biocompatibility — תאימות ביולוגית

* `load_share`: two bars with the same strain share a load in the ratio of E·A (stress shielding).
* `stem_magnesium`, `stem_titanium`, `stem_steel`, `stem_cobalt`: the table of worked shares (bone 18 GPa, tube 30/15 mm).
* `adsorption_time`: Γ = 2C√(Dt/π), written as Γ² = 4C²Dt/π, gives t = (π/D)(Γ/2C)²; `albumin_time`: 3.2–3.4·10⁻⁵ s for round input values.
* `nickel_release`, `magnesium_gas`, `viability`, `haemolysis`: the worked numbers.
* `missed_in_ten`: with the PUBLISHED prevalence of nickel allergy (axiom: 95% confidence interval 9.4–13.5 %, meta-analysis of 28 studies, 2019)
  a trial with ten people contains no allergic person with probability between 0.23 and 0.38. `ten`, `twenty_five`: the point value 11.4 %.
-/

namespace WikiPhysics.BiocompatibilityBasics

noncomputable section

def share (Eb Ab Ei Ai : ℝ) : ℝ := Eb * Ab / (Eb * Ab + Ei * Ai)

theorem load_share (Eb Ab Ei Ai s F : ℝ) (h : 0 < Eb * Ab + Ei * Ai) (hF : F = Eb * Ab * s + Ei * Ai * s) :
    Eb * Ab * s = share Eb Ab Ei Ai * F := by
  unfold share
  rw [hF]
  have h' : Eb * Ab + Ei * Ai ≠ 0 := ne_of_gt h
  first | (field_simp; done) | (field_simp; ring)

theorem stem_magnesium : (0.55 : ℝ) < share 18 675 43 225 ∧ share 18 675 43 225 < 0.56 := by
  unfold share; constructor <;> norm_num
theorem stem_titanium : (0.32 : ℝ) < share 18 675 114 225 ∧ share 18 675 114 225 < 0.33 := by
  unfold share; constructor <;> norm_num
theorem stem_steel : (0.21 : ℝ) < share 18 675 197 225 ∧ share 18 675 197 225 < 0.22 := by
  unfold share; constructor <;> norm_num
theorem stem_cobalt : (0.19 : ℝ) < share 18 675 230 225 ∧ share 18 675 230 225 < 0.20 := by
  unfold share; constructor <;> norm_num

theorem adsorption_time (G c D t : ℝ) (hc : c ≠ 0) (hD : D ≠ 0) (h : G ^ 2 = 4 * c ^ 2 * D * t / Real.pi) :
    t = Real.pi / D * (G / (2 * c)) ^ 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [div_pow, h]
  first | (field_simp; done) | (field_simp; ring)

theorem albumin_time : 3.2e-5 < Real.pi / 6e-11 * (2e-6 / (2 * 40)) ^ 2 ∧ Real.pi / 6e-11 * (2e-6 / (2 * 40)) ^ 2 < 3.4e-5 := by
  have e : Real.pi / 6e-11 * (2e-6 / (2 * 40)) ^ 2 = Real.pi * (1 / 96000) := by
    first | (ring; done) | (norm_num; ring; done) | (norm_num; done) | (ring_nf; norm_num; done)
  rw [e]
  constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]

/-- 1 µm/year of a steel with 12 % Ni, density 8 g/cm³, in µg per cm² per week; the limit is 0.5 -/
theorem nickel_release : (1.83 : ℝ) < 1e-4 * 8 * 0.12 * 1e6 / 52.18 ∧ (1e-4 : ℝ) * 8 * 0.12 * 1e6 / 52.18 < 1.85 ∧
    (0.27 : ℝ) < 0.5 / 1.84 ∧ (0.5 : ℝ) / 1.84 < 0.28 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- millilitres of hydrogen per milligram of magnesium at 37 °C -/
theorem magnesium_gas : (1.04 : ℝ) < 1 / 24.305 * (8.314 * 310.15 / 101325) * 1000 ∧
    (1 : ℝ) / 24.305 * (8.314 * 310.15 / 101325) * 1000 < 1.05 := by constructor <;> norm_num

theorem viability : ((0.85 : ℝ) - 0.05) / (1.05 - 0.05) = 0.8 ∧ ((0.65 : ℝ) - 0.05) / (1.05 - 0.05) = 0.6 := by
  constructor <;> norm_num

theorem haemolysis : ((0.09 : ℝ) - 0.05) / (1.65 - 0.05) = 0.025 := by norm_num

theorem ten : (0.29 : ℝ) < (1 - 0.114) ^ 10 ∧ ((1 : ℝ) - 0.114) ^ 10 < 0.30 := by constructor <;> norm_num

theorem twenty_five : ((1 : ℝ) - 0.114) ^ 25 < 0.05 ∧ (0.05 : ℝ) < (1 - 0.114) ^ 24 := by constructor <;> norm_num

/-- prevalence of nickel contact allergy in the general population -/
axiom nickelPrevalence : ℝ
axiom nickelPrevalence_ci : 0.094 ≤ nickelPrevalence ∧ nickelPrevalence ≤ 0.135

theorem missed_in_ten : 0.23 < (1 - nickelPrevalence) ^ 10 ∧ (1 - nickelPrevalence) ^ 10 < 0.38 := by
  obtain ⟨h1, h2⟩ := nickelPrevalence_ci
  have a : (0.865 : ℝ) ^ 10 ≤ (1 - nickelPrevalence) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
  have b : (1 - nickelPrevalence) ^ 10 ≤ (0.906 : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
  have c : (0.23 : ℝ) < 0.865 ^ 10 := by norm_num
  have d : (0.906 : ℝ) ^ 10 < 0.38 := by norm_num
  exact ⟨lt_of_lt_of_le c a, lt_of_le_of_lt b d⟩

end

end WikiPhysics.BiocompatibilityBasics
