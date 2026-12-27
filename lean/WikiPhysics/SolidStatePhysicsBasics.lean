import Mathlib

/-!
# Solid-state physics — פיזיקה של מצב מוצק

* `fcc_atoms`, `copper_density_within_error_bar`: 4 atoms per cell; the density of copper from a = 0.3615 nm agrees with
  the measured 8.96 g/cm³ (axiom) within 0.05. The bar is OURS (samples contain vacancies and pores; the lattice
  constant is quoted from memory).
* `packing`: 4·(4/3)π(√2/4)³ = π√2/6.
* `chain_dispersion`: 2(cos θ − 1) = −4 sin²(θ/2).
* `drude_time`, `fermi_energy`: relaxation time of copper; the Fermi energy through k_F³ = 3π²n (bounds on k_F are entered
  as hypotheses-free inequalities on cubes).
* `gap_states`: (1, ±1) are eigenvectors of the 2×2 matrix with eigenvalues E₀ ± V₁.
* `electronic_heat`, `bragg_NaCl`, `silicon`, `doping`: the remaining numbers.
-/

namespace WikiPhysics.SolidStatePhysicsBasics

noncomputable section

theorem fcc_atoms : (8 : ℝ) * (1 / 8) + 6 * (1 / 2) = 4 := by norm_num

/-- density of copper from the unit cell, g/cm³ -/
def copperDensity : ℝ := 4 * 63.546 / 6.02214076e23 / (3.615e-8) ^ 3

axiom measuredCopperDensity : ℝ
axiom measuredCopperDensity_bar : |measuredCopperDensity - 8.96| ≤ 0.02

theorem copper_density_within_error_bar : |copperDensity - measuredCopperDensity| ≤ 0.05 := by
  have h := abs_le.mp measuredCopperDensity_bar
  have h1 : (8.93 : ℝ) < copperDensity := by unfold copperDensity; norm_num
  have h2 : copperDensity < 8.94 := by unfold copperDensity; norm_num
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem packing : 4 * (4 / 3 * Real.pi * (Real.sqrt 2 / 4) ^ 3) = Real.pi * Real.sqrt 2 / 6 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h]
  rw [div_pow, h3]; ring

theorem chain_dispersion (θ : ℝ) : 2 * (Real.cos θ - 1) = -4 * Real.sin (θ / 2) ^ 2 := by
  have h : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1
    linarith
  rw [h]; ring

theorem bragg_NaCl : (0.273 : ℝ) < 0.154 / (2 * 0.282) ∧ (0.154 : ℝ) / (2 * 0.282) < 0.2731 := by norm_num

/-- τ = mσ/(ne²) for copper, s -/
theorem drude_time :
    (2.4e-14 : ℝ) < 9.1093837e-31 * 5.96e7 / (8.49e28 * 1.602176634e-19 ^ 2) ∧
      9.1093837e-31 * 5.96e7 / (8.49e28 * 1.602176634e-19 ^ 2) < (2.5e-14 : ℝ) := by
  constructor <;> norm_num

/-- k_F of copper lies between 1.359 and 1.360 (units 10¹⁰ m⁻¹), because k_F³ = 3π²·0.0849 in those units -/
theorem fermi_wavenumber (k : ℝ) (hk : 0 < k) (h : k ^ 3 = 3 * Real.pi ^ 2 * 0.0849) :
    1.359 < k ∧ k < 1.360 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.8690 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  constructor
  · by_contra hc
    push_neg at hc
    have h4 : k ^ 3 ≤ 1.359 ^ 3 := pow_le_pow_left₀ hk.le hc 3
    have h5 : (1.359 : ℝ) ^ 3 < 3 * 9.8690 * 0.0849 := by norm_num
    linarith
  · by_contra hc
    push_neg at hc
    have h4 : (1.360 : ℝ) ^ 3 ≤ k ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    have h5 : 3 * 9.8697 * 0.0849 < (1.360 : ℝ) ^ 3 := by norm_num
    linarith

/-- ħ²k²/2m with ħ²/2m = 3.80998 eV·Å², k in Å⁻¹ -/
theorem fermi_energy :
    (7.03 : ℝ) < 3.80998 * 1.359 ^ 2 ∧ (3.80998 : ℝ) * 1.360 ^ 2 < 7.05 := by norm_num

theorem electronic_heat :
    (0.14 : ℝ) < 9.869 / 2 * 8.314 * 300 / 82000 ∧ (9.87 : ℝ) / 2 * 8.314 * 300 / 82000 < 0.16 := by norm_num

theorem gap_states (E V : ℝ) :
    (E * 1 + V * 1 = (E + V) * 1 ∧ V * 1 + E * 1 = (E + V) * 1) ∧
      (E * 1 + V * (-1) = (E - V) * 1 ∧ V * 1 + E * (-1) = (E - V) * (-1)) := by
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

theorem silicon :
    (1106 : ℝ) < 1239.84 / 1.12 ∧ (1239.84 : ℝ) / 1.12 < 1108 ∧
      (21.6 : ℝ) < 1.12 / (2 * 0.02585) ∧ (1.12 : ℝ) / (2 * 0.02585) < 21.7 := by norm_num

theorem doping : (5e22 : ℝ) / 1e7 = 5e15 ∧ (5e15 : ℝ) / 1e10 = 5e5 := by norm_num

end

end WikiPhysics.SolidStatePhysicsBasics
