import WikiPhysics.Basic

/-!
# Gravitational lens — עדשה כבידתית

Exact checks of the derivations in the article:
* `lens_images`: the two solutions `θ± = (β ± √(β² + 4θ_E²))/2` of the point-lens equation
  `β = θ − θ_E²/θ` satisfy `θ² − βθ − θ_E² = 0`;
* `image_product`: `θ₊ θ₋ = −θ_E²` (the images lie on opposite sides of the lens);
* `magnification_u1`: the total microlensing magnification `(u² + 2)/(u√(u² + 4))` at u = 1 is
  `3/√5 ∈ (1.341, 1.342)`;
* `newton_half`: the Newtonian (Soldner) deflection `2GM/(c²b)` is exactly half of `4GM/(c²b)`;
* numbers: `solar_deflection` (`4GM⊙/(c²R⊙)` in arcseconds ∈ (1.750, 1.753), with
  GM⊙ = 1.32712440018·10²⁰ m³/s² and the IAU nominal R⊙ = 6.957·10⁸ m),
  `solar_focus` (`R⊙²c²/(4GM⊙)` ∈ (547, 549) au), `sis_einstein_radius`
  (`4π(σ/c)²·½` for σ = 250 km/s ∈ (0.900, 0.902) arcsec).

**Experimental axiom (published bar, quoted from memory).** VLBI measurement of solar light
deflection (Shapiro et al. 2004): `(1 + γ)/2 = 0.99992 ± 0.00023`. `gr_within_error_bar`: general
relativity (γ = 1, factor 1) lies in the bar; `newton_outside_error_bar`: the Newtonian factor ½ lies
far outside it.
-/

namespace WikiPhysics.GravitationalLens

open Real

theorem lens_images (β θE : ℝ) (s : ℝ) (hs : s = Real.sqrt (β ^ 2 + 4 * θE ^ 2)) :
    ((β + s) / 2) ^ 2 - β * ((β + s) / 2) - θE ^ 2 = 0 ∧
    ((β - s) / 2) ^ 2 - β * ((β - s) / 2) - θE ^ 2 = 0 := by
  have h2 : s ^ 2 = β ^ 2 + 4 * θE ^ 2 := by rw [hs]; exact Real.sq_sqrt (by positivity)
  constructor
  · linear_combination (1 / 4) * h2
  · linear_combination (1 / 4) * h2

theorem image_product (β θE s : ℝ) (h2 : s ^ 2 = β ^ 2 + 4 * θE ^ 2) :
    ((β + s) / 2) * ((β - s) / 2) = -θE ^ 2 := by
  linear_combination (-1 / 4) * h2

theorem magnification_u1 : (1.341 : ℝ) < (1 ^ 2 + 2) / (1 * Real.sqrt (1 ^ 2 + 4)) ∧
    (1 ^ 2 + 2) / (1 * Real.sqrt (1 ^ 2 + 4)) < (1.342 : ℝ) := by
  have e : (1 : ℝ) ^ 2 + 4 = 5 := by norm_num
  rw [e]
  have l : (2.2360 : ℝ) < Real.sqrt 5 := by
    have h : (2.2360 : ℝ) = Real.sqrt (2.2360 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have u : Real.sqrt 5 < (2.2361 : ℝ) := by
    have h : (2.2361 : ℝ) = Real.sqrt (2.2361 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : 0 < 1 * Real.sqrt 5 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem newton_half (G M cc b : ℝ) : 2 * G * M / (cc ^ 2 * b) = (1 / 2) * (4 * G * M / (cc ^ 2 * b)) := by
  ring

def GMsun : ℝ := 1.32712440018e20
def Rsun : ℝ := 6.957e8
def au : ℝ := 149597870700

/-- solar deflection at the limb in radians -/
noncomputable def alphaSun : ℝ := 4 * GMsun / (c ^ 2 * Rsun)

theorem solar_deflection : (1.750 : ℝ) < alphaSun * (180 * 3600 / π) ∧
    alphaSun * (180 * 3600 / π) < 1.753 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < π := Real.pi_pos
  have e : alphaSun * (180 * 3600 / π) = alphaSun * 180 * 3600 / π := by ring
  rw [e]
  have ha : (8.4900e-6 : ℝ) < alphaSun ∧ alphaSun < 8.4901e-6 := by
    unfold alphaSun GMsun c Rsun; norm_num
  obtain ⟨a1, a2⟩ := ha
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem solar_focus : (547 : ℝ) < Rsun ^ 2 * c ^ 2 / (4 * GMsun) / au ∧
    Rsun ^ 2 * c ^ 2 / (4 * GMsun) / au < 549 := by
  unfold Rsun c GMsun au; norm_num

theorem sis_einstein_radius : (0.900 : ℝ) < 4 * π * (250e3 / c) ^ 2 * (1 / 2) * (180 * 3600 / π) ∧
    4 * π * (250e3 / c) ^ 2 * (1 / 2) * (180 * 3600 / π) < 0.902 := by
  have hp : π ≠ 0 := Real.pi_pos.ne'
  have hpk : π * (180 * 3600 / π) = 180 * 3600 := by field_simp
  have e : 4 * π * (250e3 / c) ^ 2 * (1 / 2) * (180 * 3600 / π) =
      4 * (250e3 / c) ^ 2 * (1 / 2) * (π * (180 * 3600 / π)) := by ring
  rw [e, hpk]
  unfold c; norm_num

/-- Measured light-deflection factor `(1 + γ)/2`. -/
axiom deflFactor : ℝ
/-- Shapiro et al. (2004), VLBI: 0.99992 ± 0.00023. -/
axiom deflFactor_bar : (pm 0.99992 0.00023).mem deflFactor

theorem gr_within_error_bar : (pm 0.99992 0.00023).mem ((1 + 1) / 2) := by
  constructor <;> norm_num

theorem newton_outside_error_bar : ¬ (pm 0.99992 0.00023).mem ((1 + 0) / 2) := by
  rintro ⟨h1, _⟩
  norm_num at h1

end WikiPhysics.GravitationalLens
