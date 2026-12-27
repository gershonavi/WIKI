import WikiPhysics.Basic

/-!
# Acoustic attenuation — ניחות אקוסטי

* **Single relaxation process:** `relaxation_bound`: `x/(1 + x²) ≤ 1/2` for every real `x`, with
  equality at `x = 1` (`relaxation_peak`); hence `α λ = π (ΔM/M₀) ωτ/(1 + ω²τ²)` is largest at
  `ωτ = 1`, where it equals `π ΔM/(2M₀)`; for `ΔM/M₀ = 0.1` this is in `(0.157, 0.158)`.
* **Stokes–Kirchhoff numbers** (`α/f² = 2π² b/(ρ c³)`, `b` the effective viscosity):
  - water, shear viscosity only (`b = 4μ/3`, `μ = 1.002 mPa s`, `ρ = 998.2`, `c = 1482.3`):
    `α/f² ∈ (8.0, 8.2) × 10⁻¹⁵ s²/m`;
  - water with bulk viscosity `μ_B = 2.4 mPa s` (approximate value, from memory):
    `α/f² ∈ (2.25, 2.29) × 10⁻¹⁴`;
  - air (`μ = 1.81 × 10⁻⁵`, `κ = 0.0257`, `c_p = 1005`, `γ = 1.4`, `ρ = 1.204`, `c = 343`):
    `α/f² ∈ (1.39, 1.40) × 10⁻¹¹ s²/m`.
* **Ultrasound budget:** `0.5 dB/(cm MHz) · 5 MHz · 20 cm = 50 dB`, an intensity ratio `10⁻⁵`.
* **Measured value (axiom; the bar is ours).** The attenuation of water at 20 °C, `α/f²`,
  commonly quoted as about `25 × 10⁻¹⁵ s²/m`, as the axiom `α/f² ∈ [20, 30] × 10⁻¹⁵` (our bar).
  `stokes_shear_outside_error_bar`: the shear-viscosity-only prediction lies outside it (the
  classical "excess attenuation" of water); `bulk_viscosity_within_error_bar`: with the bulk
  viscosity it lies inside. The bulk-viscosity input is itself an approximate literature value,
  so the second theorem shows consistency, not an independent prediction.
* **Not checked:** the derivation of the damped wave equation, the Kramers–Kronig dispersion
  relation, and the conversion `1 Np = 20 log₁₀ e ≈ 8.686 dB`.
-/

namespace WikiPhysics.AcousticAttenuation
open Real

noncomputable section

theorem relaxation_bound (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  have h : 0 < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem relaxation_peak : (1 : ℝ) / (1 + 1 ^ 2) = 1 / 2 := by norm_num

theorem relaxation_peak_value : (0.157 : ℝ) < π * 0.1 / 2 ∧ π * 0.1 / 2 < 0.158 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> linarith

/-- `α / f² = 2 π² b / (ρ c³)`. -/
def alphaOverF2 (b ρ c : ℝ) : ℝ := 2 * π ^ 2 * b / (ρ * c ^ 3)

lemma pi_sq_bounds : (9.8690 : ℝ) < π ^ 2 ∧ π ^ 2 < 9.8697 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  constructor <;> nlinarith

theorem water_shear :
    (8.0e-15 : ℝ) < alphaOverF2 (4 / 3 * 1.002e-3) 998.2 1482.3 ∧
    alphaOverF2 (4 / 3 * 1.002e-3) 998.2 1482.3 < 8.2e-15 := by
  obtain ⟨a, b⟩ := pi_sq_bounds
  unfold alphaOverF2
  have hd : (0 : ℝ) < 998.2 * 1482.3 ^ 3 := by norm_num
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem water_bulk :
    (2.25e-14 : ℝ) < alphaOverF2 (4 / 3 * 1.002e-3 + 2.4e-3) 998.2 1482.3 ∧
    alphaOverF2 (4 / 3 * 1.002e-3 + 2.4e-3) 998.2 1482.3 < 2.29e-14 := by
  obtain ⟨a, b⟩ := pi_sq_bounds
  unfold alphaOverF2
  have hd : (0 : ℝ) < 998.2 * 1482.3 ^ 3 := by norm_num
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem air_classical :
    (1.39e-11 : ℝ) < alphaOverF2 (4 / 3 * 1.81e-5 + (1.4 - 1) * 0.0257 / 1005) 1.204 343 ∧
    alphaOverF2 (4 / 3 * 1.81e-5 + (1.4 - 1) * 0.0257 / 1005) 1.204 343 < 1.40e-11 := by
  obtain ⟨a, b⟩ := pi_sq_bounds
  unfold alphaOverF2
  have hd : (0 : ℝ) < 1.204 * 343 ^ 3 := by norm_num
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem ultrasound_budget : (0.5 : ℝ) * 5 * 20 = 50 ∧ (10 : ℝ) ^ (-(50 : ℤ) / 10 : ℤ) = 1e-5 := by
  norm_num

/-- Attenuation of water at 20 °C, `α/f²` in s²/m (measured). -/
axiom water_alpha_f2 : ℝ
/-- About `25 × 10⁻¹⁵ s²/m`; the bar `[20, 30] × 10⁻¹⁵` is ours. -/
axiom water_alpha_f2_bar : 20e-15 ≤ water_alpha_f2 ∧ water_alpha_f2 ≤ 30e-15

theorem stokes_shear_outside_error_bar :
    alphaOverF2 (4 / 3 * 1.002e-3) 998.2 1482.3 < 20e-15 := by
  have := water_shear.2; linarith

theorem bulk_viscosity_within_error_bar :
    20e-15 ≤ alphaOverF2 (4 / 3 * 1.002e-3 + 2.4e-3) 998.2 1482.3 ∧
    alphaOverF2 (4 / 3 * 1.002e-3 + 2.4e-3) 998.2 1482.3 ≤ 30e-15 := by
  obtain ⟨a, b⟩ := water_bulk
  constructor <;> linarith

end

end WikiPhysics.AcousticAttenuation
