import WikiPhysics.Basic

/-!
# Stokes' second problem — worked numbers

* the complex wavenumber: ((1+i)λ)² = 2iλ² = iω/ν when λ² = ω/(2ν);
* the wall shear: ∂u/∂y(0) = λU(sin ωt − cos ωt) = −√2 λU cos(ωt + π/4), so the fluid's force on the
  plate lags the plate velocity by 135° (cos(ωt − 3π/4)), and the mean power it feeds in is negative;
* the dissipation check: μλU²/2 = √(ρμω)U²/(2√2);
* penetration depths: water at 1 Hz 0.565 mm, sea bed (10 s waves) 1.78 mm, air at 50 Hz 0.31 mm,
  soil (annual heat wave, κ = 0.5 mm²/s) 2.24 m;
* the vibrating-wire viscometer (cylindrical Stokes problem): Goodwin & Marsh (2011) measured water at
  20 °C within 0.03 % of the ISO value 1.0016 mPa·s, expanded uncertainty 0.9 %; the ratio 1 lies in
  the bar, while a working equation built on √(ν/ω) instead of √(2ν/ω) (viscosity off by 2) is excluded.
-/

namespace WikiPhysics.StokesProblem

open Complex in
/-- ((1+i)λ)² = 2iλ². -/
theorem k_squared (l : ℂ) : ((1 + I) * l) ^ 2 = 2 * I * l ^ 2 := by
  have : (1 + I) ^ 2 = 2 * I := by ring_nf; rw [I_sq]; ring
  rw [mul_pow, this]

/-- sin x − cos x = −√2 cos(x + π/4). -/
theorem wall_shear_phase (x : ℝ) :
    Real.sin x - Real.cos x = -(Real.sqrt 2 * Real.cos (x + Real.pi / 4)) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : Real.sqrt 2 * (Real.cos x * (Real.sqrt 2 / 2) - Real.sin x * (Real.sqrt 2 / 2))
      = (Real.sqrt 2 * Real.sqrt 2) / 2 * (Real.cos x - Real.sin x) := by ring
  rw [e, h]; ring

/-- −cos(x + π/4) = cos(x − 3π/4): the drag lags the velocity by 135°. -/
theorem lag_135 (x : ℝ) : -Real.cos (x + Real.pi / 4) = Real.cos (x - 3 * Real.pi / 4) := by
  have : x - 3 * Real.pi / 4 = (x + Real.pi / 4) - Real.pi := by ring
  rw [this, Real.cos_sub_pi]

/-- Mean of cos(ωt)·cos(ωt − 3π/4) over a period is cos(3π/4)/2 = −√2/4 < 0. -/
theorem mean_power_negative : Real.cos (3 * Real.pi / 4) / 2 < 0 := by
  have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Dissipation: μλU²/2 with λ = √(ω/2ν) equals √(ρμω)U²/(2√2), written with squares:
(μλ/2)² = ρμω/8 when λ² = ω/(2ν), ν = μ/ρ. -/
theorem dissipation (μ ρ ω l : ℝ) (hρ : 0 < ρ) (hμ : 0 < μ) (hl : l ^ 2 = ω / (2 * (μ / ρ))) :
    (μ * l / 2) ^ 2 = ρ * μ * ω / 8 := by
  have : (μ * l / 2) ^ 2 = μ ^ 2 / 4 * l ^ 2 := by ring
  rw [this, hl]; field_simp; ring

/-- Water at 1 Hz: δ² = 2ν/ω = 2·1.0035e-6/(2π); δ ∈ (0.565, 0.566) mm. -/
theorem delta_water (p : ℝ) (h1 : 3.14159 < p) (h2 : p < 3.1416) :
    (0.565e-3 : ℝ) ^ 2 < 2 * 1.0035e-6 / (2 * p) ∧ 2 * 1.0035e-6 / (2 * p) < (0.566e-3 : ℝ) ^ 2 := by
  have hp : 0 < p := by linarith
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- Soil: δ² = 2κ/ω = κ·T/π with κ = 0.5e-6 m²/s, T = 3.15576e7 s; δ ∈ (2.24, 2.25) m. -/
theorem delta_soil (p : ℝ) (h1 : 3.14159 < p) (h2 : p < 3.1416) :
    (2.24 : ℝ) ^ 2 < 0.5e-6 * 3.15576e7 / p ∧ 0.5e-6 * 3.15576e7 / p < (2.25 : ℝ) ^ 2 := by
  have hp : 0 < p := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Plate in water, U = 0.1 m/s, f = 1 Hz: √(ρωμ)² = 1000·2π·1e-3 ∈ (6.283, 6.284), and the mean power
U²√(ρωμ)/(2√2) squared = U⁴ρωμ/8 ∈ (7.85e-5, 7.86e-5)·… i.e. ≈ 8.86 mW/m². -/
theorem plate_power (p : ℝ) (h1 : 3.14159 < p) (h2 : p < 3.1416) :
    (0.00886 : ℝ) ^ 2 < (0.1:ℝ) ^ 4 * (1000 * (2 * p) * 1e-3) / 8 ∧
    (0.1:ℝ) ^ 4 * (1000 * (2 * p) * 1e-3) / 8 < (0.00887 : ℝ) ^ 2 := by
  constructor <;> nlinarith

/-- Goodwin & Marsh 2011: η(vibrating wire)/η(ISO) = 1 within 0.03 %, expanded uncertainty 0.9 %. -/
axiom ratio_exp : ℝ
axiom ratio_measured : (pm 1 0.0093).mem ratio_exp

theorem stokes_layer_within_error_bar : (pm 1 0.0093).mem 1 := by
  constructor <;> norm_num

/-- Using δ = √(ν/ω) instead of √(2ν/ω) changes the inferred viscosity by a factor 2: excluded. -/
theorem wrong_depth_excluded : ¬ (pm 1 0.0093).mem 2 ∧ ¬ (pm 1 0.0093).mem 0.5 := by
  constructor <;> (rintro ⟨h1, h2⟩; revert h1 h2; norm_num)

end WikiPhysics.StokesProblem
