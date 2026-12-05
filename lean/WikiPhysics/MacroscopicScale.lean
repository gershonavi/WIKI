import WikiPhysics.Basic

/-!
# Macroscopic scale (סקאלה מקרוסקופית)

* Variance of a sum of N independent equal variables is N σ², so the relative spread
  of the mean is 1/√N.
* 1 µm³ of water holds about 3.3×10¹⁰ molecules: relative fluctuations below 10⁻⁵.
* A thrown baseball (0.145 kg, 40 m/s) has λ = h/(mv) ≈ 1.1×10⁻³⁴ m.
* C₆₀ at 220 m/s (Arndt et al. 1999): λ ≈ 2.5 pm.
-/

namespace WikiPhysics.MacroscopicScale

open Real

/-- Var(Σ Xᵢ) = N σ² for independent Xᵢ; the mean then has standard deviation σ/√N, and
relative to the mean μ: (σ/μ)/√N. Algebraic core: √(N σ²)/N = σ/√N. -/
theorem mean_spread (N σ : ℝ) (hN : 0 < N) (hσ : 0 ≤ σ) :
    √(N * σ ^ 2) / N = σ / √N := by
  have hs : 0 < √N := Real.sqrt_pos.mpr hN
  rw [Real.sqrt_mul hN.le, Real.sqrt_sq hσ, div_eq_div_iff hN.ne' hs.ne']
  have := Real.mul_self_sqrt hN.le
  linear_combination σ * this

/-- Molecules in 1 µm³ of water: 10⁻¹⁵ kg / (0.018 kg/mol) × N_A. -/
noncomputable def nWater : ℝ := 1e-15 / 0.018 * NA

theorem nWater_bounds : 3.3e10 < nWater ∧ nWater < 3.4e10 := by
  unfold nWater NA; constructor <;> norm_num

/-- 1/√N < 10⁻⁵ because N > 10¹⁰. -/
theorem water_fluct : 1 / √nWater < 1e-5 := by
  have h := nWater_bounds.1
  have hpos : (0 : ℝ) < nWater := by linarith
  have hs : (1e5 : ℝ) < √nWater := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hpos)]
  nlinarith

/-- Baseball: λ = h / (m v). -/
theorem baseball_wavelength : 1.1e-34 < h / (0.145 * 40) ∧ h / (0.145 * 40) < 1.2e-34 := by
  unfold h; constructor <;> norm_num

/-- C₆₀: m = 720 u, v = 220 m/s. -/
theorem c60_wavelength :
    2.4e-12 < h / (720 * 1.66054e-27 * 220) ∧ h / (720 * 1.66054e-27 * 220) < 2.6e-12 := by
  unfold h; constructor <;> norm_num

/-- Diffraction angle on a 100 nm grating: λ/d ≈ 25 µrad. -/
theorem c60_angle : (2.4e-12 : ℝ) / 100e-9 = 2.4e-5 ∧ (2.6e-12 : ℝ) / 100e-9 = 2.6e-5 := by
  constructor <;> norm_num

end WikiPhysics.MacroscopicScale
