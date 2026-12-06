import WikiPhysics.Basic

/-!
# Penrose–Hawking singularity theorems (משפטי הסינגולריות של פנרוז והוקינג)

* Focusing: θ(λ) = 2/(λ + c) solves the shear-free, matter-free null Raychaudhuri equation dθ/dλ = −θ²/2;
  with θ(0) = θ₀ < 0 (c = 2/θ₀) it diverges at λ = 2/|θ₀|.
* Energy conditions: a cosmological constant (p = −ρ, ρ > 0) satisfies the null condition (ρ + p = 0 ≥ 0)
  but violates the strong one (ρ + 3p = −2ρ < 0).
* Bonnet–Myers on the Earth: meridians from the north pole meet again after πR = π·6371 km ∈ (20014, 20016) km.
* Trapped surfaces of a solar-mass collapse form inside 2GM/c² ∈ (2953, 2954) m.
* Hawking's cosmological bound (timelike, SEC in the past): every past timelike geodesic is shorter than
  1/H₀ = 977.79/67.4 Gyr ∈ (14.50, 14.51) Gyr. The measured age 13.797 ± 0.023 Gyr (Planck 2018) is below it.
  Matter-only (2/(3H₀)), radiation-only (1/(2H₀)) and coasting (1/H₀) universes are excluded by the age;
  ΛCDM (0.951/H₀ from numerical integration) is inside.
-/

namespace WikiPhysics.SingularityTheorems

theorem focusing_solution (c l : ℝ) (h : l + c ≠ 0) :
    HasDerivAt (fun x => 2 * (x + c)⁻¹) (2 * (-1 / (l + c) ^ 2)) l :=
  (((hasDerivAt_id' l).add_const c).inv h).const_mul 2

theorem focusing_rhs (c l : ℝ) (h : l + c ≠ 0) : 2 * (-1 / (l + c) ^ 2) = -(2 * (l + c)⁻¹) ^ 2 / 2 := by
  first
  | (rw [mul_pow, inv_pow]; ring)
  | (field_simp; ring)
  | field_simp

theorem caustic_position (θ0 : ℝ) (h : θ0 < 0) : 0 < -(2 / θ0) ∧ -(2 / θ0) + 2 / θ0 = 0 := by
  constructor
  · have : 2 / θ0 < 0 := div_neg_of_pos_of_neg (by norm_num) h
    linarith
  · ring

theorem lambda_nec (ρ : ℝ) : ρ + (-ρ) = 0 := by ring
theorem lambda_violates_sec (ρ : ℝ) (h : 0 < ρ) : ρ + 3 * (-ρ) < 0 := by linarith

theorem earth_meridians : 20014 < Real.pi * 6371 ∧ Real.pi * 6371 < 20016 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem solar_trapped_radius : (2953 : ℝ) < 2 * 1.32712440018e20 / 299792458 ^ 2 ∧
    2 * 1.32712440018e20 / 299792458 ^ 2 < (2954 : ℝ) := by norm_num

theorem hubble_bound : (14.50 : ℝ) < 977.79 / 67.4 ∧ (977.79 : ℝ) / 67.4 < 14.51 := by norm_num

axiom age : ℝ
axiom age_bar : (pm 13.797 0.023).mem age

theorem age_below_hawking_bound (t : ℝ) (ht : (pm 13.797 0.023).mem t) : t < 977.79 / 67.4 := by
  obtain ⟨_, h2⟩ := ht
  norm_num at h2 ⊢; linarith

theorem matter_only_excluded : ¬ (pm 13.797 0.023).mem (2 / 3 * (977.79 / 67.4)) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem radiation_only_excluded : ¬ (pm 13.797 0.023).mem (1 / 2 * (977.79 / 67.4)) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem coasting_excluded : ¬ (pm 13.797 0.023).mem (977.79 / 67.4) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem lcdm_within_error_bar : (pm 13.797 0.023).mem (0.951 * (977.79 / 67.4)) := by
  constructor <;> norm_num

end WikiPhysics.SingularityTheorems
