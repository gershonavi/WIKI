import WikiPhysics.Basic

/-!
# Neutron radiation (קרינת נייטרונים)

* Free-neutron decay n → p e⁻ ν̄: Q = (m_n − m_p − m_e)c² = 939.56542 − 938.27209 − 0.51100 ≈ 0.782 MeV.
* Half-life t½ = τ ln 2.
* Elastic scattering on a nucleus of mass A: E′/E ∈ [α, 1], α = ((A − 1)/(A + 1))²,
  and the maximum loss 1 − α = 4A/(A + 1)². Hydrogen: α = 0 (a neutron can lose all its energy).
* Thermal neutrons at 20 °C: v = √(2k_BT/m_n) ≈ 2200 m/s, λ = h/(m_n v) ≈ 1.8 Å.
* Lifetime puzzle: bottle (UCNτ 2021) τ = 877.75 ± 0.34 s; beam (Yue et al. 2013) τ = 887.7 ± 2.2 s.
  The two error bars do not overlap; in particular "τ ≈ 887 s" is excluded by the bottle value.
-/

namespace WikiPhysics.NeutronRadiation

open Real

theorem q_value : 0.782 < (939.56542 : ℝ) - 938.27209 - 0.51100 ∧ (939.56542 : ℝ) - 938.27209 - 0.51100 < 0.783 := by
  constructor <;> norm_num

theorem half_life (τ : ℝ) (h1 : 877.41 ≤ τ) (h2 : τ ≤ 878.09) : 608 < τ * Real.log 2 ∧ τ * Real.log 2 < 609 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor <;> nlinarith

theorem max_energy_loss (A : ℝ) (hA : 0 < A) : 1 - ((A - 1) / (A + 1)) ^ 2 = 4 * A / (A + 1) ^ 2 := by
  have h : (A + 1) ^ 2 ≠ 0 := by positivity
  rw [div_pow, one_sub_div h]
  congr 1; ring

theorem hydrogen_alpha : ((1 - 1) / (1 + 1) : ℝ) ^ 2 = 0 := by norm_num

theorem carbon_loss : 0.284 < (4 * 12 / (12 + 1) ^ 2 : ℝ) ∧ (4 * 12 / (12 + 1) ^ 2 : ℝ) < 0.285 := by
  constructor <;> norm_num

theorem thermal_speed :
    2197 < √(2 * kB * 293.15 / 1.67492750e-27) ∧ √(2 * kB * 293.15 / 1.67492750e-27) < 2201 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num [kB]
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num [kB]

theorem thermal_wavelength (v : ℝ) (hv1 : 2197 < v) (hv2 : v < 2201) :
    1.79e-10 < h / (1.67492750e-27 * v) ∧ h / (1.67492750e-27 * v) < 1.81e-10 := by
  have hv : 0 < v := by linarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]; simp only [h]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; simp only [h]; nlinarith

/-! ## The neutron-lifetime puzzle -/

axiom tau_bottle : ℝ
axiom tau_bottle_bar : (pm 877.75 0.34).mem tau_bottle
axiom tau_beam : ℝ
axiom tau_beam_bar : (pm 887.7 2.2).mem tau_beam

theorem bars_disjoint (x : ℝ) : ¬ ((pm 877.75 0.34).mem x ∧ (pm 887.7 2.2).mem x) := by
  unfold Bar.mem pm; rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; norm_num at h1 h2; linarith

theorem bottle_within_error_bar : (pm 877.75 0.34).mem 877.75 := by
  unfold Bar.mem pm; norm_num

theorem tau_887_excluded : ¬ (pm 877.75 0.34).mem 887 := by
  unfold Bar.mem pm; norm_num

/-! ## Worked examples (rule 2א) -/

/-- Natural cadmium: n = 4.63·10²² cm⁻³, σ_a = 2520 b for thermal neutrons:
    Σ = nσ between 116 and 117.5 cm⁻¹ (mean free path below 0.09 mm). -/
theorem cadmium_sigma : (116 : ℝ) < 4.63e22 * 2520e-24 ∧ 4.63e22 * 2520e-24 < (117.5 : ℝ) := by norm_num

theorem cadmium_mfp : 1 / (4.63e22 * 2520e-24 : ℝ) < 0.0086 := by norm_num

/-- 1 mm of cadmium: transmission e^{−Σ·0.1} with Σ·0.1 > 11.6, i.e. less than e^{−11}. -/
theorem cadmium_1mm_exponent : (11 : ℝ) < 4.63e22 * 2520e-24 * 0.1 := by norm_num

end WikiPhysics.NeutronRadiation
