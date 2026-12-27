import Mathlib

/-!
# Cosmological constant problem — בעיית הקבוע הקוסמולוגי

* `zero_point_integral`: ∫₀^Λ k³ dk/(4π²) = Λ⁴/(16π²).
* `planck_prediction`: with a Planck cutoff the prediction exceeds 1.3e74 GeV⁴.
* `vacuum_density_kg`: from the measured H₀ and Ω_Λ, ρ_Λ lies between 5.6e-27 and 6.1e-27 kg/m³.
* `vacuum_density_GeV4`: the same in GeV⁴ lies between 2.4e-47 and 2.7e-47.
* `discrepancy`: prediction / observation > 10¹²⁰.
* `visible_light_discrepancy`: a cutoff at 3 eV is already more than 10¹⁰ times too large.
* `higgs_potential_minimum`: V(v) = −m_H² v²/8.
* `vacuum_accelerates`: p = −ρ gives ρ + 3p = −2ρ.
* `unimodular`: the trace-free part of a vacuum source is zero.
* `not_zero`, `anthropic_bound`: Ω_Λ ≠ 0, and ρ_Λ < 125 ρ_m.
* `equality_epoch`: a³ = 0.3153/0.6847 lies between 0.77³ and 0.774³.

Experimental axioms (Planck 2018, published 68% bars, quoted from memory):
H₀ = 67.36 ± 0.54 km/s/Mpc, Ω_Λ = 0.6847 ± 0.0073.
The conversion factors and G are rounded constants.
-/

namespace WikiPhysics.CosmologicalConstantProblem

noncomputable section

open Real

theorem zero_point_integral (L : ℝ) :
    (∫ k in (0 : ℝ)..L, k ^ 3) / (4 * π ^ 2) = L ^ 4 / (16 * π ^ 2) := by
  have h : (∫ k in (0 : ℝ)..L, k ^ 3) = L ^ 4 / 4 := by rw [integral_pow]; norm_num
  have := Real.pi_ne_zero
  rw [h]
  first | (field_simp; ring) | field_simp

/-- energy density of one massless scalar with cutoff L (GeV), in GeV⁴ -/
def rhoCut (L : ℝ) : ℝ := L ^ 4 / (16 * π ^ 2)

theorem sixteen_pi_sq : 16 * π ^ 2 < 158 ∧ 0 < 16 * π ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem planck_prediction : (1.3e74 : ℝ) < rhoCut 1.22e19 := by
  unfold rhoCut
  rw [lt_div_iff₀ sixteen_pi_sq.2]
  have := sixteen_pi_sq.1
  calc (1.3e74 : ℝ) * (16 * π ^ 2) ≤ 1.3e74 * 158 := by
        apply mul_le_mul_of_nonneg_left this.le (by norm_num)
    _ < 1.22e19 ^ 4 := by norm_num

/-- Hubble constant in km/s/Mpc -/
axiom H0 : ℝ
/-- Planck 2018: 67.36 ± 0.54 -/
axiom H0_bar : |H0 - 67.36| ≤ 0.54
axiom OmegaL : ℝ
/-- Planck 2018: 0.6847 ± 0.0073 -/
axiom OmegaL_bar : |OmegaL - 0.6847| ≤ 0.0073

/-- vacuum mass density in kg/m³; 1 Mpc = 3.0857e19 km, G = 6.6743e-11 -/
def rhoKg : ℝ := OmegaL * (3 * (H0 / 3.0857e19) ^ 2 / (8 * π * 6.6743e-11))

theorem H0_bounds : (66.82 : ℝ) ≤ H0 ∧ H0 ≤ (67.90 : ℝ) := by
  have h := abs_le.mp H0_bar
  constructor <;> linarith [h.1, h.2]

theorem OmegaL_bounds : (0.6774 : ℝ) ≤ OmegaL ∧ OmegaL ≤ (0.6920 : ℝ) := by
  have h := abs_le.mp OmegaL_bar
  constructor <;> linarith [h.1, h.2]

theorem rhoKg_eq : rhoKg = OmegaL * H0 ^ 2 / π * (3 / (3.0857e19 ^ 2 * 8 * 6.6743e-11)) := by
  unfold rhoKg
  have := Real.pi_ne_zero
  field_simp

theorem product_bounds : (3023 : ℝ) < OmegaL * H0 ^ 2 ∧ OmegaL * H0 ^ 2 < (3191 : ℝ) := by
  obtain ⟨a, b⟩ := H0_bounds
  obtain ⟨c, d⟩ := OmegaL_bounds
  have h1 : (4464 : ℝ) < H0 ^ 2 := by nlinarith
  have h2 : H0 ^ 2 < (4611 : ℝ) := by nlinarith
  constructor
  · have h3 : (0.6774 : ℝ) * H0 ^ 2 ≤ OmegaL * H0 ^ 2 :=
      mul_le_mul_of_nonneg_right c (by positivity)
    linarith
  · have h4 : OmegaL * H0 ^ 2 ≤ (0.6920 : ℝ) * H0 ^ 2 :=
      mul_le_mul_of_nonneg_right d (by positivity)
    linarith

theorem vacuum_density_kg : (5.6e-27 : ℝ) < rhoKg ∧ rhoKg < (6.1e-27 : ℝ) := by
  obtain ⟨a, b⟩ := product_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have l : (961 : ℝ) < OmegaL * H0 ^ 2 / π := by rw [lt_div_iff₀ p0]; linarith
  have u : OmegaL * H0 ^ 2 / π < (1016 : ℝ) := by rw [div_lt_iff₀ p0]; linarith
  rw [rhoKg_eq]
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_right l (by norm_num)); norm_num
  · refine lt_trans (mul_lt_mul_of_pos_right u (by norm_num)) ?_; norm_num

/-- 1 kg/m³ in GeV⁴: c² / (1.602177e-10 J per GeV) · (1.97327e-16 GeV·m)³ -/
def toGeV4 : ℝ := 299792458 ^ 2 / 1.602177e-10 * 1.97327e-16 ^ 3

theorem vacuum_density_GeV4 : (2.4e-47 : ℝ) < rhoKg * toGeV4 ∧ rhoKg * toGeV4 < (2.7e-47 : ℝ) := by
  obtain ⟨a, b⟩ := vacuum_density_kg
  have k : (0 : ℝ) < toGeV4 := by unfold toGeV4; norm_num
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_right a k); unfold toGeV4; norm_num
  · refine lt_trans (mul_lt_mul_of_pos_right b k) ?_; unfold toGeV4; norm_num

/-- the Planck-cutoff prediction is more than 10¹²⁰ times the observed density -/
theorem discrepancy : (10 : ℝ) ^ 120 * (rhoKg * toGeV4) < rhoCut 1.22e19 := by
  refine lt_trans ?_ planck_prediction
  have h := vacuum_density_GeV4.2
  have : (10 : ℝ) ^ 120 * (rhoKg * toGeV4) < 10 ^ 120 * 2.7e-47 :=
    mul_lt_mul_of_pos_left h (by norm_num)
  refine lt_trans this ?_
  norm_num

theorem visible_light_discrepancy : (10 : ℝ) ^ 10 * (rhoKg * toGeV4) < rhoCut 3e-9 := by
  have h := vacuum_density_GeV4.2
  have a : (10 : ℝ) ^ 10 * (rhoKg * toGeV4) < 10 ^ 10 * 2.7e-47 :=
    mul_lt_mul_of_pos_left h (by norm_num)
  refine lt_trans a ?_
  unfold rhoCut
  rw [lt_div_iff₀ sixteen_pi_sq.2]
  have := sixteen_pi_sq.1
  calc (10 : ℝ) ^ 10 * 2.7e-47 * (16 * π ^ 2) ≤ 10 ^ 10 * 2.7e-47 * 158 := by
        apply mul_le_mul_of_nonneg_left this.le (by norm_num)
    _ < 3e-9 ^ 4 := by norm_num

/-- with μ² = lam v² and m_H² = 2 lam v² -/
theorem higgs_potential_minimum (lam v : ℝ) :
    -(1 / 2) * (lam * v ^ 2) * v ^ 2 + 1 / 4 * lam * v ^ 4 = -((2 * lam * v ^ 2) * v ^ 2 / 8) := by
  ring

theorem higgs_number : (1.18e8 : ℝ) < 125.25 ^ 2 * 246.22 ^ 2 / 8 ∧
    125.25 ^ 2 * 246.22 ^ 2 / 8 < (1.20e8 : ℝ) := by constructor <;> norm_num

theorem vacuum_accelerates (rho : ℝ) : rho + 3 * (-rho) = -2 * rho := by ring

/-- T = −ρ g has trace −4ρ, and its trace-free part vanishes -/
theorem unimodular (rho g : ℝ) : -rho * g - 1 / 4 * g * (-4 * rho) = 0 := by ring

theorem not_zero : OmegaL ≠ 0 := by
  have := OmegaL_bounds.1
  intro h; rw [h] at this; norm_num at this

theorem anthropic_bound : OmegaL < 125 * (1 - OmegaL) := by linarith [OmegaL_bounds.2]

theorem equality_epoch : (0.77 : ℝ) ^ 3 < 0.3153 / 0.6847 ∧
    0.3153 / 0.6847 < (0.774 : ℝ) ^ 3 := by constructor <;> norm_num

end

end WikiPhysics.CosmologicalConstantProblem
