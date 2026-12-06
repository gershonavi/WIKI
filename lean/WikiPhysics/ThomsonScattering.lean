import WikiPhysics.Basic

/-!
# Thomson scattering — the optical depth of the reionized universe

* Experimental axiom: Thomson optical depth to reionization from the large-angle CMB polarization
  (Planck 2018 VI, A&A 641, A6 (2020), TT,TE,EE+lowE+lensing): τ = 0.0544 ± 0.0073.
* Theory: free electrons scatter with σ_T = (8π/3) r_e²; in flat ΛCDM without radiation the integral
  τ = σ_T c ∫ n_e dt has the closed form τ = K f [√(Ω_m(1+z)³ + Ω_Λ) − 1], with
  K = σ_T c Ω_b H₀ /(4π G m_p Ω_m). Hydrogen and helium ionized once at z_re = 7.67 (f₁ = 1 − Y + Y/4),
  helium's second electron at z = 3.5 (f₂ = Y/4): τ = 0.0542 — inside. (z_re itself is Planck's fit to τ,
  so this part is a consistency check; the exclusions carry the information.)
* Excluded: instantaneous reionization at z = 6 (τ = 0.0387), and scattering off protons instead of
  electrons (σ ∝ 1/m², factor (m_e/m_p)² ≈ 3 × 10⁻⁷).
* Check: σ_T = (8π/3) r_e² with CODATA r_e = 2.8179403205 × 10⁻¹⁵ m gives 6.6524587 × 10⁻²⁹ m².
-/

namespace WikiPhysics.ThomsonScattering

/-- Planck 2018: τ = 0.0544 ± 0.0073. -/
axiom tau_planck : ℝ
axiom tau_planck_measured : (pm 0.0544 0.0073).mem tau_planck

noncomputable def K : ℝ :=
  6.6524587051e-29 * 299792458 * (0.02237 / 0.6736 ^ 2) * (67.36e3 / 3.0856775814913673e22) /
    (4 * Real.pi * 6.67430e-11 * 1.67262192e-27 * 0.3153)

theorem K_bounds : 0.004852 < K ∧ K < 0.004853 := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  unfold K
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- τ for given K and the two square-root factors s = √(Ω_m(1+z)³ + Ω_Λ). -/
noncomputable def tau (k s_re s_he : ℝ) : ℝ := k * ((1 - 0.2454 + 0.2454 / 4) * (s_re - 1) + 0.2454 / 4 * (s_he - 1))

theorem s_bounds : 14.358 < Real.sqrt (0.3153 * 8.67 ^ 3 + 0.6847) ∧ Real.sqrt (0.3153 * 8.67 ^ 3 + 0.6847) < 14.359 ∧
    5.4236 < Real.sqrt (0.3153 * 4.5 ^ 3 + 0.6847) ∧ Real.sqrt (0.3153 * 4.5 ^ 3 + 0.6847) < 5.4237 ∧
    10.432 < Real.sqrt (0.3153 * 7 ^ 3 + 0.6847) ∧ Real.sqrt (0.3153 * 7 ^ 3 + 0.6847) < 10.433 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  | exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem tau_zre_within_error_bar :
    (pm 0.0544 0.0073).mem (tau K (Real.sqrt (0.3153 * 8.67 ^ 3 + 0.6847)) (Real.sqrt (0.3153 * 4.5 ^ 3 + 0.6847))) := by
  obtain ⟨k1, k2⟩ := K_bounds
  obtain ⟨a1, a2, b1, b2, -, -⟩ := s_bounds
  unfold tau
  constructor
  · change (0.0544 : ℝ) - 0.0073 ≤ _; nlinarith
  · change _ ≤ (0.0544 : ℝ) + 0.0073; nlinarith

theorem late_reionization_excluded :
    ¬ (pm 0.0544 0.0073).mem (tau K (Real.sqrt (0.3153 * 7 ^ 3 + 0.6847)) (Real.sqrt (0.3153 * 4.5 ^ 3 + 0.6847))) := by
  obtain ⟨k1, k2⟩ := K_bounds
  obtain ⟨-, -, b1, b2, c1, c2⟩ := s_bounds
  unfold tau
  rintro ⟨h1, _⟩
  change (0.0544 : ℝ) - 0.0073 ≤ _ at h1
  nlinarith

theorem proton_scattering_excluded :
    ¬ (pm 0.0544 0.0073).mem (0.0544 * (9.1093837e-31 / 1.67262192e-27) ^ 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem sigma_T_check (pi_val : ℝ) (h1 : 3.141592 < pi_val) (h2 : pi_val < 3.141593) :
    6.65245e-29 < 8 * pi_val / 3 * (2.8179403205e-15) ^ 2 ∧ 8 * pi_val / 3 * (2.8179403205e-15) ^ 2 < 6.65247e-29 := by
  constructor <;> nlinarith

end WikiPhysics.ThomsonScattering
