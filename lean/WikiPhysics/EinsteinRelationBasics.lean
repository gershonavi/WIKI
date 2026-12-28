import Mathlib

/-!
# Einstein relation (kinetic theory) — יחס איינשטיין

* `balance`: the profile n₀·exp(−F z/kT) carries no net current for D = μkT (derivative proved); `balance_forces_relation`: conversely, zero net
  current of this profile with F ≠ 0 forces D = μkT.
* `microscopic`: μ = τ/m, D = ⟨v²⟩τ, m⟨v²⟩ = kT give D = μkT.
* `metal`: D = μ·n·(dE/dn) with n·dE/dn = (2/3)E gives (2/3)μE.
* `sugar`, `bead`, `bead_height`, `salt`, `copper`, `silicon`: worked numbers (kT at 298.15 K = 4.1164·10⁻²¹ J).
* `germanium_within_error_bar`: kT/e at 303 ± 1 K lies inside the PUBLISHED result D/μ = 0.0268 ± 0.0013 V
  (Transistor Teachers Summer School, Phys. Rev. 88, 1368, 1952), whose temperature bar ±1 K is published as well.
-/

namespace WikiPhysics.EinsteinRelationBasics

noncomputable section

def profile (n0 F kT z : ℝ) : ℝ := n0 * Real.exp (-(F / kT) * z)

theorem profile_deriv (n0 F kT z : ℝ) : HasDerivAt (profile n0 F kT) (-(F / kT) * profile n0 F kT z) z := by
  have h := (((hasDerivAt_id' z).const_mul (-(F / kT))).exp).const_mul n0
  refine h.congr_deriv ?_
  unfold profile
  ring

/-- diffusion current −D n' plus drift current −μF n vanish -/
theorem balance (n0 F kT mu z : ℝ) (hk : kT ≠ 0) :
    -(mu * kT) * (-(F / kT) * profile n0 F kT z) - mu * F * profile n0 F kT z = 0 := by
  have e : kT * (F / kT) = F := by field_simp
  linear_combination (mu * profile n0 F kT z) * e

theorem balance_forces_relation (n F kT mu D : ℝ) (hn : n ≠ 0) (hF : F ≠ 0) (hk : kT ≠ 0)
    (h : -D * (-(F / kT) * n) - mu * F * n = 0) : D = mu * kT := by
  have h1 : (D / kT - mu) * (F * n) = 0 := by
    have : (D / kT - mu) * (F * n) = -D * (-(F / kT) * n) - mu * F * n := by ring
    rw [this, h]
  have h2 : D / kT - mu = 0 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hF hn)
  have h3 : D / kT = mu := by linarith
  rw [← h3, div_mul_cancel₀ _ hk]

theorem microscopic (m τ v2 kT : ℝ) (hm : m ≠ 0) (h : m * v2 = kT) : v2 * τ = τ / m * kT := by
  rw [← h]
  first | (field_simp; done) | (field_simp; ring)

theorem metal (mu n dEdn EF : ℝ) (h : n * dEdn = 2 / 3 * EF) : mu * (n * dEdn) = 2 / 3 * mu * EF := by rw [h]; ring

/-- radius 0.4719 nm: 6πηDr = kT within 0.2 % -/
theorem sugar : (0.47e-9 : ℝ) < 4.1164e-21 / (6 * Real.pi * 8.9e-4 * 5.2e-10) ∧ 4.1164e-21 / (6 * Real.pi * 8.9e-4 * 5.2e-10) < (0.473e-9 : ℝ) := by
  have hp := Real.pi_pos
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num; nlinarith

theorem bead : (4.90e-13 : ℝ) < 4.1164e-21 / (6 * Real.pi * 8.9e-4 * 0.5e-6) ∧ 4.1164e-21 / (6 * Real.pi * 8.9e-4 * 0.5e-6) < (4.92e-13 : ℝ) := by
  have hp := Real.pi_pos
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num; nlinarith

theorem bead_height : (1.59e-5 : ℝ) < 4.1164e-21 / 2.57e-16 ∧ (4.1164e-21 : ℝ) / 2.57e-16 < 1.61e-5 := by constructor <;> norm_num

theorem salt : (0.01263 : ℝ) < 96485 ^ 2 / (8.314 * 298.15) * (1.334e-9 + 2.032e-9) ∧
    (96485 : ℝ) ^ 2 / (8.314 * 298.15) * (1.334e-9 + 2.032e-9) < 0.01265 := by constructor <;> norm_num

theorem copper : (200 : ℝ) < 2 / 3 * 7 * 43 ∧ (2 : ℝ) / 3 * 7 * 43 < 201 ∧ (204 : ℝ) < 1 / 3 * 1.57e6 * 39e-9 * 1e4 ∧ (1 : ℝ) / 3 * 1.57e6 * 39e-9 * 1e4 < 205 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem silicon : (36 : ℝ) < 1400 * 0.02585 ∧ (1400 : ℝ) * 0.02585 < 36.2 := by constructor <;> norm_num

/-- k_B/e in volts per kelvin (exact SI values) -/
def thermalVoltage (T : ℝ) : ℝ := 1.380649e-23 / 1.602176634e-19 * T

axiom diffusionOverMobility : ℝ
axiom diffusionOverMobility_bar : |diffusionOverMobility - 0.0268| ≤ 0.0013
axiom labTemperature : ℝ
axiom labTemperature_bar : |labTemperature - 303| ≤ 1

theorem germanium_within_error_bar : |thermalVoltage labTemperature - 0.0268| < 0.0013 := by
  have h := abs_le.mp labTemperature_bar
  have a : (8.6e-5 : ℝ) < 1.380649e-23 / 1.602176634e-19 := by norm_num
  have b : (1.380649e-23 : ℝ) / 1.602176634e-19 < 8.7e-5 := by norm_num
  unfold thermalVoltage
  rw [abs_lt]
  constructor <;> nlinarith [h.1, h.2]

theorem germanium_difference : |diffusionOverMobility - thermalVoltage labTemperature| < 0.0026 := by
  have h := abs_lt.mp germanium_within_error_bar
  have k := abs_le.mp diffusionOverMobility_bar
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2, k.1, k.2]

end

end WikiPhysics.EinsteinRelationBasics
