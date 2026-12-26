import WikiPhysics.Basic

/-!
# Lead glass (זכוכית עופרת)

Checks of the worked examples of the article. All inputs are rounded material values
(our inputs), not measurements in this file.

* **Lead in PbO**: `207.2/(207.2 + 16.00)` is between 0.928 and 0.929; 24 % PbO is therefore
  between 22.2 % and 22.3 % lead by mass.
* **Fresnel reflectance** at normal incidence `((n − 1)/(n + 1))²`: between 0.0425 and 0.0426
  for `n = 1.52`, between 0.067 and 0.068 for `n = 1.7`.
* **Total internal reflection**: `sin θ_c = 1/n`; for `n = 1.7` this is between 0.588 and 0.589.
* **Cherenkov threshold** in `n = 1.65`: `β > 1/n` (between 0.606 and 0.607); the electron
  threshold `γ = n/√(n² − 1)` lies between 1.257 and 1.258.
* **Frank–Tamm yield** for `β = 1`, `n = 1.65`, between 300 and 600 nm:
  `2πα (1 − 1/n²)(1/λ₁ − 1/λ₂)` between 480 and 490 photons per cm (`α = 1/137.036`).
* **Half-value layer** `ln 2 / μ` with our estimated `μ = 0.47 cm⁻¹` at 662 keV: between 1.47
  and 1.48 cm.

No experimental axiom: the article's numbers are conversions of tabulated glass properties;
none is a prediction that can be compared with an independent measurement here.
-/

namespace WikiPhysics.LeadGlass

open Real

theorem lead_fraction : 0.928 < (207.2 : ℝ) / (207.2 + 16.00) ∧ (207.2 : ℝ) / (207.2 + 16.00) < 0.929 := by
  constructor <;> norm_num

theorem crystal_lead : 0.222 < (0.24 : ℝ) * (207.2 / (207.2 + 16.00)) ∧
    (0.24 : ℝ) * (207.2 / (207.2 + 16.00)) < 0.223 := by
  constructor <;> norm_num

noncomputable def fresnel (n : ℝ) : ℝ := ((n - 1) / (n + 1)) ^ 2

theorem fresnel_soda : 0.0425 < fresnel 1.52 ∧ fresnel 1.52 < 0.0426 := by
  unfold fresnel; constructor <;> norm_num
theorem fresnel_lead : 0.067 < fresnel 1.7 ∧ fresnel 1.7 < 0.068 := by
  unfold fresnel; constructor <;> norm_num

theorem critical_sine : 0.588 < (1 : ℝ) / 1.7 ∧ (1 : ℝ) / 1.7 < 0.589 := by
  constructor <;> norm_num

theorem cherenkov_beta : 0.606 < (1 : ℝ) / 1.65 ∧ (1 : ℝ) / 1.65 < 0.607 := by
  constructor <;> norm_num

theorem cherenkov_gamma : 1.257 < 1.65 / Real.sqrt (1.65 ^ 2 - 1) ∧ 1.65 / Real.sqrt (1.65 ^ 2 - 1) < 1.258 := by
  have h1 : (1.3124 : ℝ) < Real.sqrt (1.65 ^ 2 - 1) := by
    rw [show (1.3124 : ℝ) = Real.sqrt (1.3124 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt (1.65 ^ 2 - 1) < 1.3125 := by
    rw [show (1.3125 : ℝ) = Real.sqrt (1.3125 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : 0 < Real.sqrt (1.65 ^ 2 - 1) := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Photons per cm. -/
noncomputable def yieldPerCm : ℝ := 2 * π / 137.036 * (1 - 1 / 1.65 ^ 2) * (1 / 300e-9 - 1 / 600e-9) / 100

theorem yield_bounds : 480 < yieldPerCm ∧ yieldPerCm < 490 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hk : yieldPerCm = π * (2 / 137.036 * (1 - 1 / 1.65 ^ 2) * (1 / 300e-9 - 1 / 600e-9) / 100) := by
    unfold yieldPerCm; ring
  have c1 : (153.8 : ℝ) < 2 / 137.036 * (1 - 1 / 1.65 ^ 2) * (1 / 300e-9 - 1 / 600e-9) / 100 := by norm_num
  have c2 : (2 / 137.036 * (1 - 1 / 1.65 ^ 2) * (1 / 300e-9 - 1 / 600e-9) / 100 : ℝ) < 154 := by norm_num
  rw [hk]
  generalize (2 / 137.036 * (1 - 1 / 1.65 ^ 2) * (1 / 300e-9 - 1 / 600e-9) / 100 : ℝ) = k at c1 c2 ⊢
  constructor <;> nlinarith

theorem hvl_bounds : 1.47 < Real.log 2 / 0.47 ∧ Real.log 2 / 0.47 < 1.48 := by
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end WikiPhysics.LeadGlass
