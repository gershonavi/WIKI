import Mathlib

/-!
# Actinide — אקטיניד

* `f_shell`: 2(2·3 + 1) = 14.
* `u238_activity`: ln 2/T·N_A/M for U-238 with T = 4.468·10⁹ years lies between 12 400 and 12 470 Bq/g.
* `u238_within_error_bar`: agreement with the tabulated specific activity (axiom: 12 440 Bq/g, OUR bar ±40) within 100.
* `pu239_ratio`: activities scale as 1/(T·M): Pu-239 is about 1.8·10⁵ times more active per gram than U-238.
* `pu238_heat`: 6.336·10¹¹ × 5.593 MeV is 0.56–0.57 W/g.
* `fission_energy`: 1 kg of U-235 at 200 MeV per fission gives 8.2·10¹³ J.
* `oklo_direction`: the U-235 share falls with time because its half-life is the shorter one (numbers of half-lives).

Half-lives are tabulated values; powers 2^(−t/T) were computed numerically and are not checked here.
* `transmutation`: charge and mass-number bookkeeping of Pu-239 + α → Cm-242 + n.
* `secular_equilibrium`: equal activities give N₂/N₁ = T₂/T₁; `radium_per_tonne`: about 0.34 g of Ra-226 per tonne of uranium.
* `diffusion_factor`: √(352/349) is between 1.0042 and 1.0044; `enrichment_ratio`; `dose`: the added worked examples.
-/

namespace WikiPhysics.ActinideActivity

noncomputable section

theorem f_shell : 2 * (2 * 3 + 1) = 14 ∧ 103 - 89 + 1 = 15 := by norm_num

/-- Bq per gram, half-life in years, molar mass in g/mol -/
def activity (T M : ℝ) : ℝ := Real.log 2 * (6.02214076e23 / (T * 3.15576e7 * M))

theorem u238_activity : 12400 < activity 4.468e9 238.05 ∧ activity 4.468e9 238.05 < 12470 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have c1 : (17941 : ℝ) < 6.02214076e23 / (4.468e9 * 3.15576e7 * 238.05) := by norm_num
  have c2 : (6.02214076e23 : ℝ) / (4.468e9 * 3.15576e7 * 238.05) < 17943 := by norm_num
  unfold activity
  constructor <;> nlinarith

axiom measuredU238 : ℝ
axiom measuredU238_bar : |measuredU238 - 12440| ≤ 40

theorem u238_within_error_bar : |activity 4.468e9 238.05 - measuredU238| ≤ 100 := by
  have h := abs_le.mp measuredU238_bar
  obtain ⟨h1, h2⟩ := u238_activity
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem pu239_ratio : (1.8e5 : ℝ) < (4.468e9 * 238.05) / (2.411e4 * 239.05) ∧
    (4.468e9 * 238.05 : ℝ) / (2.411e4 * 239.05) < 1.9e5 := by norm_num

theorem pu238_heat : (0.56 : ℝ) < 6.336e11 * 5.593 * 1.602e-13 ∧ (6.336e11 : ℝ) * 5.593 * 1.602e-13 < 0.57 := by
  constructor <;> norm_num

theorem fission_energy :
    (8.2e13 : ℝ) < 1000 / 235 * 6.022e23 * 200 * 1.602e-13 ∧ (1000 : ℝ) / 235 * 6.022e23 * 200 * 1.602e-13 < 8.3e13 := by
  constructor <;> norm_num

theorem oklo_direction : (6.4 : ℝ) < 4.54 / 0.704 ∧ (4.54 : ℝ) / 0.704 < 6.5 ∧ (1.01 : ℝ) < 4.54 / 4.468 ∧
    (4.54 : ℝ) / 4.468 < 1.02 := by norm_num

theorem transmutation : 94 + 2 = 96 + 0 ∧ 239 + 4 = 242 + 1 := by norm_num

theorem secular_equilibrium (N₁ N₂ T₁ T₂ k : ℝ) (hk : k ≠ 0) (h1 : T₁ ≠ 0) (h2 : T₂ ≠ 0) (hN : N₁ ≠ 0)
    (h : k / T₁ * N₁ = k / T₂ * N₂) : N₂ / N₁ = T₂ / T₁ := by
  have h3 : N₁ * T₂ = N₂ * T₁ := by
    have h4 : k / T₁ * N₁ * (T₁ * T₂) = k / T₂ * N₂ * (T₁ * T₂) := by rw [h]
    have h5 : k / T₁ * N₁ * (T₁ * T₂) = k * (N₁ * T₂) := by
      first | (field_simp; done) | (field_simp; ring)
    have h6 : k / T₂ * N₂ * (T₁ * T₂) = k * (N₂ * T₁) := by
      first | (field_simp; done) | (field_simp; ring)
    rw [h5, h6] at h4
    exact mul_left_cancel₀ hk h4
  rw [div_eq_div_iff hN h1]
  linarith

theorem radium_per_tonne : (0.33 : ℝ) < 1e6 * (1600 / 4.468e9) * (226 / 238) ∧
    (1e6 : ℝ) * (1600 / 4.468e9) * (226 / 238) < 0.35 := by constructor <;> norm_num

theorem diffusion_factor : (1.0042 : ℝ) ^ 2 < 352 / 349 ∧ (352 : ℝ) / 349 < 1.0044 ^ 2 := by
  constructor <;> norm_num

theorem enrichment_ratio : (4.9 : ℝ) < (0.035 / 0.965) / (0.0072 / 0.9928) ∧
    ((0.035 : ℝ) / 0.965) / (0.0072 / 0.9928) < 5.1 := by constructor <;> norm_num

theorem dose : (0.16 : ℝ) < 2300 * 5.15 * 1.602e-13 / 1e-3 * 86400 ∧
    (2300 : ℝ) * 5.15 * 1.602e-13 / 1e-3 * 86400 < 0.17 := by constructor <;> norm_num

end

end WikiPhysics.ActinideActivity
