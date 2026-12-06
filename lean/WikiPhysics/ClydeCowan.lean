import WikiPhysics.Basic

/-!
# Clyde Cowan — the antineutrino cross-section and the factor of two

* Experimental axiom: σ(ν̄ p → n e⁺) per fission antineutrino = (11 ± 2.6) × 10⁻⁴⁴ cm²
  (Reines & Cowan, Phys. Rev. 113, 273 (1959)).
* Theory: the two-component (parity-violating) neutrino doubles the 1956 four-component prediction:
  2 × 6.3 = 12.6 — inside.
* Excluded: the four-component prediction 6.3 × 10⁻⁴⁴ cm², even at the top of its ±25 % band (7.875).
* Worked numbers: protons per cm³ of water, the mean free path (≈ 160 light-years of water),
  σ at 3 MeV from σ ≈ 9.52 × 10⁻⁴⁴ E_e p_e, the number of collisions to thermalize a neutron.
-/

namespace WikiPhysics.ClydeCowan

/-- In units of 10⁻⁴⁴ cm². -/
axiom sigma : ℝ
axiom sigma_measured : (pm 11 2.6).mem sigma

theorem two_component_within_error_bar : (pm 11 2.6).mem (2 * 6.3) := by
  constructor <;> norm_num

theorem four_component_excluded : ¬ (pm 11 2.6).mem 6.3 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem four_component_upper_edge_excluded : ¬ (pm 11 2.6).mem (6.3 * 1.25) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Free protons per cm³ of water and the mean free path for σ = 10⁻⁴³ cm². -/
theorem mean_free_path :
    (6.68e22 : ℝ) < 2 * 6.02214076e23 / 18.015 ∧ (2 * 6.02214076e23 / 18.015 : ℝ) < 6.69e22 ∧
    (1.49e20 : ℝ) < 1 / (6.69e22 * 1e-43) ∧ (1 / (6.68e22 * 1e-43) : ℝ) < 1.50e20 ∧
    (158 : ℝ) < 1.49e20 / 9.4607e17 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- σ at E_ν = 3 MeV: E_e = 1.707, p_e = √(1.707² − 0.511²) ∈ (1.628, 1.629). -/
theorem sigma_3MeV (p : ℝ) (hp : p = Real.sqrt (1.707 ^ 2 - 0.511 ^ 2)) :
    1.628 < p ∧ p < 1.629 ∧ 2.64e-43 < 9.52e-44 * 1.707 * p ∧ 9.52e-44 * 1.707 * p < (2.65e-43 : ℝ) := by
  have h1 : (1.628:ℝ) < p := by rw [hp]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : p < (1.629:ℝ) := by rw [hp]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨h1, h2, by nlinarith, by nlinarith⟩

/-- Thermalization on hydrogen (ξ = 1): ln(10⁴/0.025) ≈ 12.9 collisions; bounded via exp. -/
theorem collisions : Real.exp 12 < 10000 / 0.025 ∧ (10000 / 0.025 : ℝ) < Real.exp 13 := by
  have e1 := Real.exp_one_lt_d9; have e2 := Real.exp_one_gt_d9
  have h12 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  have h13 : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h12, h13]
  constructor
  · calc Real.exp 1 ^ 12 < (2.7182818286:ℝ) ^ 12 := pow_lt_pow_left₀ e1 (by positivity) (by norm_num)
      _ < 10000 / 0.025 := by norm_num
  · calc (10000 / 0.025 : ℝ) < (2.7182818283:ℝ) ^ 13 := by norm_num
      _ < Real.exp 1 ^ 13 := pow_lt_pow_left₀ e2 (by norm_num) (by norm_num)

end WikiPhysics.ClydeCowan
