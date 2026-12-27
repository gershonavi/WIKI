import WikiPhysics.Basic

/-!
# Photometry (optics) — פוטומטריה (אופטיקה)

**No experimental axiom**: photometric quantities are defined by convention (the candela
definition fixes K_cd = 683 lm/W at 540 THz; the CIE luminosity functions are standardized
tables), so there is no measured value to compare with. The file checks the worked numbers:

* `candela_wavelength`: `c / 540 THz` is 555.1–555.2 nm.
* `green_watt`: 1 W at 555 nm (V = 1) is 683 lm; `red_watt`: 1 W at 700 nm with
  V(700 nm) = 0.0041 is 2.80 lm (between 2.80 and 2.81).
* `isotropic_flux`: an isotropic 100 cd source emits `4π·100` lm, between 1256 and 1257 lm.
* `inverse_square`: 100 cd at 2 m gives 25 lx at normal incidence; `oblique`: at 30°
  (cos 30° = √3/2) 21.65–21.66 lx.
* `lambert_hemisphere`: `∫₀^{π/2} cos θ sin θ · 2π dθ = π` is used in the article in the form
  `M = π L`; checked here as the antiderivative identity `d/dθ (sin² θ / 2) = sin θ cos θ`
  (`hemisphere_antiderivative`) and its values at 0 and π/2.
* `paper_luminance`: a Lambertian sheet with reflectance 0.8 under 500 lx has
  `L = 0.8·500/π` between 127.3 and 127.4 cd/m².
* `bulb_efficacy`: 900 lm from 60 W is 15 lm/W; from 15 W, 60 lm/W; `bulb_fraction`: 45 W of
  60 W is 75%.
-/

namespace WikiPhysics.PhotometryOptics

noncomputable section

theorem candela_wavelength :
    (555.1e-9 : ℝ) < 299792458 / 540e12 ∧ (299792458 : ℝ) / 540e12 < 555.2e-9 := by
  constructor <;> norm_num

theorem green_watt : (683 : ℝ) * 1 * 1 = 683 := by norm_num

theorem red_watt : (2.80 : ℝ) ≤ 683 * 0.0041 * 1 ∧ (683 : ℝ) * 0.0041 * 1 < 2.81 := by
  constructor <;> norm_num

theorem isotropic_flux : (1256 : ℝ) < 4 * Real.pi * 100 ∧ 4 * Real.pi * 100 < 1257 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> linarith

theorem inverse_square : (100 : ℝ) / 2 ^ 2 = 25 := by norm_num

theorem oblique :
    (21.65 : ℝ) < 25 * (Real.sqrt 3 / 2) ∧ 25 * (Real.sqrt 3 / 2) < 21.66 := by
  have h1 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [show (1.732 : ℝ) = Real.sqrt (1.732 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 3 < 1.7328 := by
    rw [show (1.7328 : ℝ) = Real.sqrt (1.7328 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

theorem cos30 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six

theorem hemisphere_antiderivative (θ : ℝ) :
    HasDerivAt (fun x => Real.sin x ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := by
  have h := ((Real.hasDerivAt_sin θ).pow 2).div_const 2
  convert h using 1
  simp
  ring

theorem hemisphere_values :
    Real.sin (Real.pi / 2) ^ 2 / 2 - Real.sin 0 ^ 2 / 2 = 1 / 2 ∧ 2 * Real.pi * (1 / 2) = Real.pi := by
  constructor
  · simp
  · ring

theorem paper_luminance :
    (127.3 : ℝ) < 0.8 * 500 / Real.pi ∧ 0.8 * 500 / Real.pi < 127.4 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem bulb_efficacy : (900 : ℝ) / 60 = 15 ∧ (900 : ℝ) / 15 = 60 := by
  constructor <;> norm_num

theorem bulb_fraction : (45 : ℝ) / 60 = 0.75 := by norm_num

end

end WikiPhysics.PhotometryOptics
