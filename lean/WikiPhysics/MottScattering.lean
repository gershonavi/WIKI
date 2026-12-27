import Mathlib

/-!
# Mott scattering — פיזור מוט

Checks of the formulas and worked numbers in the article.

* `ultrarelativistic_factor`: 1 − sin²(θ/2) = cos²(θ/2), so for β → 1 the Mott factor is cos²(θ/2),
  and it vanishes at θ = π (`backscatter_zero`).
* `one_MeV_factor`: for a 1 MeV electron (γ = 1 + 1/0.51099895), 1 − β²·sin²(45°) = 1 − β²/2 lies between
  0.5571 and 0.5572.
* `beta_half_energy`: β = 1/2 means γ = 1/√(3/4), and the kinetic energy (γ − 1)·511 keV is between 79.0
  and 79.1 keV.
* `recoil_example`: E′/E = 1/(1 + (2E/Mc²)sin²(θ/2)) for E = 500 MeV on a proton (938.272 MeV) at 90° is
  between 0.6523 and 0.6524.
* `form_factor_zero`: for R = 5 fm the first zero qR = 4.4934 gives ħcq between 177.3 and 177.4 MeV,
  and sin(θ/2) = ħcq/(2·500 MeV) between 0.1773 and 0.1774.
* `identical_90`: at 90° in the CM frame the three terms are 4, 4 and the interference 8: bosons give 16
  (twice the classical 8), unpolarized spin-½ fermions 4 + 4 − 4 = 4 (half of it).
* `polarimeter`: N_L = 10 500, N_R = 9 500 give A = 0.05 and, with S = 0.2, P = 0.25; the statistical
  error 1/√20000 is between 0.00707 and 0.00708, i.e. δP between 0.0353 and 0.0354.

No experimental axiom: S = 0.2 and the counts are illustrative; the electron and proton rest energies
are written with their CODATA digits as plain numbers.
-/

namespace WikiPhysics.MottScattering

noncomputable section

open Real

theorem ultrarelativistic_factor (θ : ℝ) : 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by
  have := Real.cos_sq_add_sin_sq (θ / 2)
  linarith

theorem backscatter_zero : Real.cos (π / 2) ^ 2 = 0 := by
  rw [Real.cos_pi_div_two]; norm_num

theorem one_MeV_factor :
    (0.5571 : ℝ) < 1 - (1 - 1 / (1 + 1 / 0.51099895) ^ 2) / 2 ∧
      1 - (1 - 1 / (1 + 1 / 0.51099895) ^ 2) / 2 < (0.5572 : ℝ) := by
  constructor <;> norm_num

theorem beta_half_energy :
    (79.0 : ℝ) < (1 / Real.sqrt (3 / 4) - 1) * 511 ∧ (1 / Real.sqrt (3 / 4) - 1) * 511 < 79.1 := by
  have s1 : (0.86602 : ℝ) < Real.sqrt (3 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (3 / 4) < 0.86603 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : (0 : ℝ) < Real.sqrt (3 / 4) := by linarith
  have i1 : (1.1546 : ℝ) < 1 / Real.sqrt (3 / 4) := by
    rw [lt_div_iff₀ hs]; nlinarith
  have i2 : 1 / Real.sqrt (3 / 4) < (1.15479 : ℝ) := by
    rw [div_lt_iff₀ hs]; nlinarith
  constructor <;> nlinarith

theorem recoil_example :
    (0.6523 : ℝ) < 1 / (1 + (2 * 500 / 938.272) * (1 / 2)) ∧
      1 / (1 + (2 * 500 / 938.272) * (1 / 2)) < (0.6524 : ℝ) := by
  constructor <;> norm_num

theorem form_factor_zero :
    (177.3 : ℝ) < 197.327 * (4.4934 / 5) ∧ 197.327 * (4.4934 / 5) < (177.4 : ℝ) ∧
      (0.1773 : ℝ) < 197.327 * (4.4934 / 5) / (2 * 500) ∧
      197.327 * (4.4934 / 5) / (2 * 500) < (0.1774 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem identical_90 :
    1 / (1 / 2 : ℝ) ^ 2 = 4 ∧ 2 * 1 / ((1 / 2 : ℝ) * (1 / 2)) = 8 ∧
      (4 : ℝ) + 4 + 8 = 2 * (4 + 4) ∧ (4 : ℝ) + 4 - 4 = (4 + 4) / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem polarimeter :
    ((10500 : ℝ) - 9500) / (10500 + 9500) = 0.05 ∧ (0.05 : ℝ) / 0.2 = 0.25 ∧
      (0.00707 : ℝ) < 1 / Real.sqrt 20000 ∧ 1 / Real.sqrt 20000 < (0.00708 : ℝ) ∧
      (0.0353 : ℝ) < 1 / Real.sqrt 20000 / 0.2 ∧ 1 / Real.sqrt 20000 / 0.2 < (0.0354 : ℝ) := by
  have s1 : (141.42 : ℝ) < Real.sqrt 20000 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 20000 < 141.43 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : (0 : ℝ) < Real.sqrt 20000 := by linarith
  have i1 : (0.00707 : ℝ) < 1 / Real.sqrt 20000 := by
    rw [lt_div_iff₀ hs]; nlinarith
  have i2 : 1 / Real.sqrt 20000 < (0.00708 : ℝ) := by
    rw [div_lt_iff₀ hs]; nlinarith
  refine ⟨by norm_num, by norm_num, i1, i2, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end

end WikiPhysics.MottScattering
