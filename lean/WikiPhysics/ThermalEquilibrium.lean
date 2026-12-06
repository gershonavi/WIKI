import WikiPhysics.Basic

/-!
# Thermal equilibrium — radiative equilibrium and the Stefan–Boltzmann constant

* Experimental axiom: NPL cryogenic-radiometer measurement of σ with a black body near the triple point
  of water (Quinn & Martin, Phil. Trans. R. Soc. A 316, 85 (1985)):
  σ = (5.66967 ± 0.00076) × 10⁻⁸ W m⁻² K⁻⁴.
* Theory: Planck's law integrated, σ = 2π⁵k⁴/(15h³c²) = 5.670374 × 10⁻⁸ (exact SI constants) — inside.
* Excluded: Wien's approximation (∫x³e⁻ˣ = 6 instead of π⁴/15): 12πk⁴/(h³c²) = 5.239 × 10⁻⁸.
* Worked numbers: coffee-and-mug final temperature and time constant, Earth's effective temperature,
  isothermal scale height of the atmosphere, Tolman gradient g/c².
-/

namespace WikiPhysics.ThermalEquilibrium

/-- Quinn & Martin 1985: σ = 5.66967(76) × 10⁻⁸. -/
axiom sigma_npl : ℝ
axiom sigma_npl_measured : (pm 5.66967e-8 0.00076e-8).mem sigma_npl

noncomputable def sigma_planck : ℝ := 2 * Real.pi ^ 5 * kB ^ 4 / (15 * h ^ 3 * c ^ 2)

theorem sigma_bounds : 5.67036e-8 < sigma_planck ∧ sigma_planck < 5.67039e-8 := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have a : (3.141592 : ℝ) ^ 5 < Real.pi ^ 5 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have b : Real.pi ^ 5 < (3.141593 : ℝ) ^ 5 := pow_lt_pow_left₀ p2 (by linarith) (by norm_num)
  unfold sigma_planck kB h c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith [a]
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith [b]

theorem planck_within_error_bar : (pm 5.66967e-8 0.00076e-8).mem sigma_planck := by
  obtain ⟨h1, h2⟩ := sigma_bounds; constructor <;> norm_num <;> linarith

theorem wien_excluded : ¬ (pm 5.66967e-8 0.00076e-8).mem (12 * Real.pi * kB ^ 4 / (h ^ 3 * c ^ 2)) := by
  have p2 := Real.pi_lt_d6
  have hw : 12 * Real.pi * kB ^ 4 / (h ^ 3 * c ^ 2) < 5.3e-8 := by
    unfold kB h c; rw [div_lt_iff₀ (by norm_num)]; nlinarith [p2]
  rintro ⟨h1, _⟩
  change (5.66967e-8 : ℝ) - 0.00076e-8 ≤ 12 * Real.pi * kB ^ 4 / (h ^ 3 * c ^ 2) at h1
  linarith

theorem coffee_final : (65.98 : ℝ) < (837.2 * 80 + 255 * 20) / (837.2 + 255) ∧
    (837.2 * 80 + 255 * 20) / (837.2 + 255 : ℝ) < 66.0 := by
  constructor <;> norm_num

theorem coffee_tau : (97.7 : ℝ) < 837.2 * 255 / (2 * (837.2 + 255)) ∧ 837.2 * 255 / (2 * (837.2 + 255) : ℝ) < 97.8 := by
  constructor <;> norm_num

/-- Two bodies, ΔT relaxing: the final temperature is the C-weighted mean (energy conservation). -/
theorem final_temperature (C1 C2 T1 T2 Tf : ℝ) (hC : C1 + C2 ≠ 0)
    (h : C1 * (Tf - T1) + C2 * (Tf - T2) = 0) : Tf = (C1 * T1 + C2 * T2) / (C1 + C2) := by
  field_simp; linarith

theorem earth_effective : (254.5 : ℝ) ^ 4 < 1361 * 0.70 / 4 / 5.670374419e-8 ∧
    1361 * 0.70 / 4 / 5.670374419e-8 < (254.7 : ℝ) ^ 4 := by
  constructor <;> norm_num

theorem scale_height : 8710 < kB * 288 / (28.0134 * 1.66053906660e-27 * 9.81) ∧
    kB * 288 / (28.0134 * 1.66053906660e-27 * 9.81) < 8716 := by
  unfold kB; constructor <;> norm_num

theorem tolman_gradient : 1.09e-16 < 9.81 / c ^ 2 ∧ 9.81 / c ^ 2 < 1.10e-16 := by
  unfold c; constructor <;> norm_num

end WikiPhysics.ThermalEquilibrium
