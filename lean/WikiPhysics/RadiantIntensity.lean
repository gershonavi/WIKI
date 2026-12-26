import WikiPhysics.Basic

/-!
# Radiant intensity — עוצמת קרינה

Exact checks of the derivations in the article:
* `sphere_polar_integral`: `∫₀^π sin θ dθ = 2`, so an isotropic source has `Φ = 2π · 2 · I = 4π I`;
* `lambert_integral`: `∫₀^{π/2} sin θ cos θ dθ = 1/2`, so a Lambertian emitter has
  `Φ = 2π · I₀ · 1/2 = π I₀`;
* `spectral_conversion`: from `ν = c/λ`, `|dλ/dν| = λ²/c`, so `I_ν = I_λ λ²/c` (algebraic form);
* numbers: `lamp_100W` (100/(4π) ∈ (7.957, 7.958) W/sr), `laser_pointer`
  (5 mW in a cone of half-angle 0.5 mrad: 5·10⁻³/(π (0.5·10⁻³)²) ∈ (6366, 6367) W/sr),
  `candela_wavelength` (c/540 THz ∈ (555.17, 555.18) nm), `solar_intensity`
  (L⊙/(4π) ∈ (3.046, 3.047)·10²⁵ W/sr with the IAU nominal L⊙ = 3.828·10²⁶ W).

**Experimental axiom (published bar).** The total solar irradiance at 1 au,
`TSI ∈ [1360.3, 1361.3]` W/m² (Kopp & Lean 2011: 1360.8 ± 0.5 W/m²).
`solar_irradiance_within_error_bar`: `E = I/r² = L⊙/(4π au²)` with the IAU nominal luminosity and
the exact astronomical unit lies in the bar. This is a consistency check rather than a prediction:
the IAU nominal L⊙ was itself chosen from the measured irradiance.
-/

namespace WikiPhysics.RadiantIntensity

open Real intervalIntegral

theorem sphere_polar_integral : ∫ x in (0:ℝ)..π, Real.sin x = 2 := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi]
  norm_num

theorem lambert_integral : ∫ x in (0:ℝ)..(π / 2), Real.sin x * Real.cos x = 1 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) (π / 2),
      HasDerivAt (fun x => Real.sin x * Real.sin x / 2) (Real.sin x * Real.cos x) x := by
    intro x _
    have h := ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_sin x)).div_const 2
    convert h using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)]
  simp [Real.sin_pi_div_two]

theorem isotropic_flux (I : ℝ) : 2 * π * (2 * I) = 4 * π * I := by ring

theorem lambert_flux (I0 : ℝ) : 2 * π * (I0 * (1 / 2)) = π * I0 := by ring

theorem spectral_conversion (Ilam lam cc : ℝ) (hc : cc ≠ 0) (hl : lam ≠ 0) :
    Ilam * (cc / (cc / lam) ^ 2) = Ilam * lam ^ 2 / cc := by
  first | (field_simp; ring) | field_simp

theorem lamp_100W : (7.957 : ℝ) < 100 / (4 * π) ∧ 100 / (4 * π) < 7.958 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 4 * π := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem laser_pointer : (6366 : ℝ) < 5e-3 / (π * (0.5e-3) ^ 2) ∧ 5e-3 / (π * (0.5e-3) ^ 2) < 6367 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < π * (0.5e-3 : ℝ) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem candela_wavelength : (555.17 : ℝ) < c / 540e12 * 1e9 ∧ c / 540e12 * 1e9 < 555.18 := by
  unfold c; norm_num

def Lsun : ℝ := 3.828e26
def au : ℝ := 149597870700

theorem solar_intensity : (3.046e25 : ℝ) < Lsun / (4 * π) ∧ Lsun / (4 * π) < 3.047e25 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 4 * π := by positivity
  unfold Lsun
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Total solar irradiance at 1 au (W/m²). -/
axiom TSI : ℝ
/-- Kopp & Lean (2011): 1360.8 ± 0.5 W/m². -/
axiom TSI_bar : (pm 1360.8 0.5).mem TSI

theorem solar_irradiance_within_error_bar : (pm 1360.8 0.5).mem (Lsun / (4 * π) / au ^ 2) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 4 * π * au ^ 2 := by unfold au; positivity
  have e1 : Lsun / (4 * π) / au ^ 2 = Lsun / (4 * π * au ^ 2) := by
    rw [div_div]
  rw [e1]
  constructor
  · change (1360.8 : ℝ) - 0.5 ≤ _
    rw [le_div_iff₀ hp]; unfold Lsun au; nlinarith
  · change _ ≤ (1360.8 : ℝ) + 0.5
    rw [div_le_iff₀ hp]; unfold Lsun au; nlinarith

end WikiPhysics.RadiantIntensity
