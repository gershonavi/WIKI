import WikiPhysics.Basic

/-!
# Kinematic viscosity (צמיגות קינמטית)

Checks of the derivations and worked numbers in the article.

Algebra and arithmetic (no data):
* `ns_divided`: dividing the momentum equation ρ a = −∇p + μ ∇²u by ρ leaves only ν = μ/ρ
  in front of the viscous term (checked as a scalar identity).
* `reynolds_as_time_ratio`: U L/ν equals the ratio of the diffusion time L²/ν to the advection
  time L/U.
* `pipe_reynolds`: water (ν = 10⁻⁶ m²/s) at 0.2 m/s in a 1 cm pipe has Re = 2000.
* `model_speed`: to match Re with the same model, water needs 1/15 of the air speed when
  ν_air = 1.5 × 10⁻⁵ and ν_water = 10⁻⁶ m²/s.
* `capillary_inversion`: from the flow time of a capillary viscometer
  t = 8 ν L V/(π r⁴ g h) one gets ν = π r⁴ g h t/(8 L V), i.e. ν = K t.
* `kinetic_air`: the elementary kinetic estimate ν ≈ v̄ λ/3 with v̄ = 467 m/s, λ = 68 nm is in
  (1.05, 1.06) × 10⁻⁵ m²/s; `altitude_air`: μ/ρ = 1.46 × 10⁻⁵/0.41 ∈ (3.56, 3.57) × 10⁻⁵.
* `stokes_layer_water`: 2√(ν t) for water after 1 s is exactly 2 mm.
* `vortex_core`: the Lamb–Oseen core radius √(4 ν t) grows like √t (for t' = 4t it doubles).

Experiment (one axiom):
* `nu_water20` ∈ [1.0024, 1.0044] mm²/s: kinematic viscosity of water at 20 °C, the reference
  value for capillary-viscometer calibration being about 1.0034 mm²/s (quoted from memory). The
  bar is **ours** (±0.001 mm²/s).
* `water_within_error_bar`: the definition ν = μ/ρ with the separately measured μ = 1.0016 mPa s
  and ρ = 998.21 kg/m³ (both from memory, their bars not propagated) gives 1.00339–1.00340
  mm²/s, inside the bar. `wrong_density_excluded`: dividing the same μ by the density of air
  (1.204 kg/m³) instead of water's gives a value far outside the bar.
-/

namespace WikiPhysics.KinematicViscosity

noncomputable section

theorem ns_divided (ρ a gp μ lap : ℝ) (hρ : ρ ≠ 0) (h : ρ * a = -gp + μ * lap) :
    a = -gp / ρ + (μ / ρ) * lap := by
  calc a = (ρ * a) / ρ := by rw [mul_div_cancel_left₀ a hρ]
    _ = (-gp + μ * lap) / ρ := by rw [h]
    _ = -gp / ρ + (μ / ρ) * lap := by ring

theorem reynolds_as_time_ratio (U L ν : ℝ) (hU : U ≠ 0) (hL : L ≠ 0) (hν : ν ≠ 0) :
    (L ^ 2 / ν) / (L / U) = U * L / ν := by
  first | (field_simp; ring) | field_simp

theorem pipe_reynolds : (0.2 : ℝ) * 0.01 / 1e-6 = 2000 := by norm_num

theorem model_speed (Ua : ℝ) : Ua * (1e-6 / 1.5e-5) = Ua / 15 := by ring

theorem capillary_inversion (ν L V r g h t : ℝ) (hr : r ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hL : L ≠ 0) (hV : V ≠ 0) (ht : t = 8 * ν * L * V / (Real.pi * r ^ 4 * g * h)) :
    ν = Real.pi * r ^ 4 * g * h * t / (8 * L * V) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [ht]
  first | (field_simp; ring) | field_simp

theorem kinetic_air : (1.05e-5 : ℝ) < 467 * 68e-9 / 3 ∧ (467 : ℝ) * 68e-9 / 3 < 1.06e-5 := by
  constructor <;> norm_num

theorem altitude_air : (3.56e-5 : ℝ) < 1.46e-5 / 0.41 ∧ (1.46e-5 : ℝ) / 0.41 < 3.57e-5 := by
  constructor <;> norm_num

theorem stokes_layer_water : 2 * Real.sqrt (1e-6 * 1) = (2e-3 : ℝ) := by
  have : (1e-6 : ℝ) * 1 = (1e-3) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]; norm_num

theorem vortex_core (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    Real.sqrt (4 * ν * (4 * t)) = 2 * Real.sqrt (4 * ν * t) := by
  have : 4 * ν * (4 * t) = 2 ^ 2 * (4 * ν * t) := by ring
  rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-! ### Water at 20 °C (values in mm²/s) -/

def barWater : Bar := ⟨1.0024, 1.0044⟩

axiom nu_water20 : ℝ
axiom nu_water20_measured : barWater.mem nu_water20

/-- μ/ρ in mm²/s: (1.0016e-3 Pa s)/(998.21 kg/m³) × 10⁶. -/
def nuFromMuRho : ℝ := 1.0016e-3 / 998.21 * 1e6

theorem nuFromMuRho_value : (1.00339 : ℝ) < nuFromMuRho ∧ nuFromMuRho < 1.00341 := by
  unfold nuFromMuRho; constructor <;> norm_num

theorem water_within_error_bar : barWater.mem nuFromMuRho := by
  obtain ⟨a, b⟩ := nuFromMuRho_value
  unfold barWater Bar.mem; constructor <;> linarith

theorem wrong_density_excluded : ¬ barWater.mem (1.0016e-3 / 1.204 * 1e6) := by
  unfold barWater Bar.mem; norm_num

end

end WikiPhysics.KinematicViscosity
