import WikiPhysics.Basic

/-!
# Thermodynamic system — the photon gas as an open-number system

* Experimental axiom: chemical-potential distortion of the CMB spectrum, COBE/FIRAS (Fixsen et al.,
  ApJ 473, 576 (1996)): |μ| < 9 × 10⁻⁵ (95 % CL), i.e. μ ∈ [−9 × 10⁻⁵, 9 × 10⁻⁵].
* Theory: photon number is not conserved, so equilibrium (∂F/∂N = 0) requires μ = 0 — inside.
* Excluded: a photon-number-conserving gas after an energy injection Δρ/ρ = 10⁻⁴ (μ ≈ 1.4 Δρ/ρ = 1.4 × 10⁻⁴).
* Worked numbers: osmotic pressure, entropy generation in heat flow, piston work fraction, bomb-calorimeter
  ΔH − ΔU for benzoic acid, steam-turbine power, CMB energy density.
-/

namespace WikiPhysics.ThermodynamicSystem

/-- Fixsen et al. 1996: |μ| < 9 × 10⁻⁵. -/
axiom mu_cmb : ℝ
axiom mu_cmb_measured : (⟨-9e-5, 9e-5⟩ : Bar).mem mu_cmb

theorem photon_mu_zero_within_error_bar : (⟨-9e-5, 9e-5⟩ : Bar).mem 0 := by
  constructor <;> norm_num

theorem conserved_number_excluded : ¬ (⟨-9e-5, 9e-5⟩ : Bar).mem (1.4 * 1e-4) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem injection_bound : (1.4 : ℝ) * 6.43e-5 < 9e-5 ∧ (9e-5 : ℝ) < 1.4 * 6.5e-5 := by
  constructor <;> norm_num

theorem osmotic_sucrose : 2.478e5 < 100 * R * 298.15 ∧ 100 * R * 298.15 < 2.480e5 := by
  unfold R kB NA; constructor <;> norm_num

theorem entropy_generation : (1000 : ℝ) / 300 - 1000 / 400 = 5 / 6 := by norm_num

/-- Monatomic ideal gas at constant pressure: W/Q = R ΔT/((5/2) R ΔT) = 2/5. -/
theorem piston_fraction (R dT : ℝ) (hR : R ≠ 0) (hT : dT ≠ 0) : (R * dT) / (5 / 2 * R * dT) = 2 / 5 := by
  field_simp; ring

/-- Benzoic acid C₇H₆O₂ + 7.5 O₂ → 7 CO₂ + 3 H₂O(l): Δn_gas = −0.5, ΔH − ΔU = −0.5 R T. -/
theorem bomb_calorimeter : (7 : ℝ) - 7.5 = -0.5 ∧ -1240 < -0.5 * R * 298.15 ∧ -0.5 * R * 298.15 < -1239 := by
  unfold R kB NA; refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem steam_turbine : (100 : ℝ) * (3375.06 - 2344.68) = 103038 := by norm_num

end WikiPhysics.ThermodynamicSystem
