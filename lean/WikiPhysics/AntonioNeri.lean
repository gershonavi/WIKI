import WikiPhysics.Basic

/-!
# Antonio Neri — lead glass, iron colour, Fresnel sparkle

* Experimental axiom: the certified density of NIST SRM 1827b (lead-silica glass, nominally
  45.3 % PbO) at 20 °C, 3593.800 ± 0.033 kg/m³ (expanded uncertainty, ≈ 95 %).
* Within (honest note: a sensitivity check with the certificate's own α = 8.9 × 10⁻⁶ /K, not
  an independent density): the same block at 20.3 °C stays inside the bar.
* Excluded: the block at 20.5 °C, the Gladstone–Dale prediction from the nominal composition
  and the information refractive index (3560.5 kg/m³), and soda-lime glass (2500 kg/m³).
* Calculations: Gladstone–Dale sum Σ wᵢKᵢ and predicted n; Fresnel reflectance of soda-lime
  and lead glass; molar concentration of 0.1 % FeO in glass and the Beer–Lambert transmission
  of 1 cm at ε ≈ 30 L mol⁻¹ cm⁻¹ (via the absorbance).
-/

namespace WikiPhysics.AntonioNeri

axiom rho1827b : ℝ
axiom nist_srm1827b : (pm 3593.800 0.033).mem rho1827b

theorem warm_by_0_3K_within_error_bar :
    (pm 3593.800 0.033).mem ((3593.800 : ℝ) / (1 + 3 * 8.9e-6 * 0.3)) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem warm_by_0_5K_excluded : ¬ (pm 3593.800 0.033).mem ((3593.800 : ℝ) / (1 + 3 * 8.9e-6 * 0.5)) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem gladstone_dale_excluded :
    ¬ (pm 3593.800 0.033).mem ((0.61822 : ℝ) /
      (0.46 * 0.207 + 0.453 * 0.137 + 0.056 * 0.189 + 0.025 * 0.181 + 0.006 * 0.207) * 1000) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem soda_lime_excluded : ¬ (pm 3593.800 0.033).mem (2500 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem gladstone_dale_sum :
    (0.46 : ℝ) * 0.207 + 0.453 * 0.137 + 0.056 * 0.189 + 0.025 * 0.181 + 0.006 * 0.207 = 0.173632 ∧
      (1.623 : ℝ) < 1 + 3.5938 * 0.173632 ∧ (1 : ℝ) + 3.5938 * 0.173632 < 1.625 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem fresnel :
    (0.0425 : ℝ) < ((1.52 - 1) / (1.52 + 1)) ^ 2 ∧ (((1.52 : ℝ) - 1) / (1.52 + 1)) ^ 2 < 0.0426 ∧
      (0.0557 : ℝ) < ((1.61822 - 1) / (1.61822 + 1)) ^ 2 ∧
      (((1.61822 : ℝ) - 1) / (1.61822 + 1)) ^ 2 < 0.0558 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 0.1 % FeO in glass of 2.5 g/cm³: mol/L; absorbance of 1 cm at ε = 30. -/
theorem iron_absorbance :
    (0.0347 : ℝ) < 2.5 * 0.001 / 71.844 * 1000 ∧ (2.5 : ℝ) * 0.001 / 71.844 * 1000 < 0.0349 ∧
      (1.04 : ℝ) < 30 * (2.5 * 0.001 / 71.844 * 1000) ∧ (30 : ℝ) * (2.5 * 0.001 / 71.844 * 1000) < 1.05 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.AntonioNeri
