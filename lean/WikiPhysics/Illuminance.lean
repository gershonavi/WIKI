import WikiPhysics.Basic

/-!
# Illuminance

Checks for the Hebrew article "הארה (פוטומטריה)":

* 1 foot = 0.3048 m exactly, so 1 foot-candle = 1/0.09290304 lx (10.7639–10.7640 lx) and
  1 phot = 10⁴ lx = 929.0304 fc exactly (not 929.030400001);
* the eye's range 10⁸ lx / 5×10⁻⁵ lx = 2×10¹²;
* cosine and inverse-square laws: with `cos θ = h/D` and `D² = h² + x²`, `I cos θ/D² = I h/D³`;
* Lambert: `∫₀^{π/2} sin θ cos θ dθ = 1/2`, so the hemisphere integral of `cos θ dΩ` is `2π · 1/2 = π`
  and `L = E R/π`;
* the total solar irradiance (an axiom, 1360.8 ± 0.5 W/m²) times a luminous efficacy of 93 lm/W gives
  126 500–126 600 lx above the atmosphere; the magnitude formula with −14.18 gives about 1.06×10⁵ lx for the
  Sun, more than 15 % lower.
-/

namespace WikiPhysics.Illuminance

open WikiPhysics

theorem footcandle : (10.7639 : ℝ) < 1 / 0.3048 ^ 2 ∧ 1 / (0.3048 : ℝ) ^ 2 < 10.7640 := by norm_num

theorem phot_in_fc : (10000 : ℝ) * 0.3048 ^ 2 = 929.0304 := by norm_num

theorem eye_range : (1e8 : ℝ) / 5e-5 = 2e12 := by norm_num

theorem cosine_inverse_square (I h D : ℝ) (hD : D ≠ 0) : I * (h / D) / D ^ 2 = I * h / D ^ 3 := by
  field_simp

theorem lambert_half : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.cos θ = 1 / 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x => Real.sin x ^ 2 / 2) (Real.sin x * Real.cos x) x := by
    intro x _
    have := ((Real.hasDerivAt_sin x).pow 2).div_const 2
    refine this.congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [Real.sin_pi_div_two]

theorem lambert_pi : 2 * Real.pi * (1 / 2) = Real.pi := by ring

theorem lambertian_luminance (E R : ℝ) (hπ : Real.pi ≠ 0) : Real.pi * (E * R / Real.pi) = E * R := by
  field_simp

/-- Total solar irradiance at 1 au (W/m²). -/
axiom tsi : ℝ
axiom tsi_bar : (pm 1360.8 0.5).mem tsi

theorem solar_illuminance (S : ℝ) (h : (pm 1360.8 0.5).mem S) : 126500 < 93 * S ∧ 93 * S < 126600 := by
  obtain ⟨h1, h2⟩ := h
  simp only [pm] at h1 h2
  constructor <;> linarith

/-- The magnitude formula with −14.18 gives `10^{(−14.18+26.74)/2.5} = 1.057×10⁵` lx for the Sun (evaluated
    numerically); this is more than 15 % below the 126 500 lx implied by the solar irradiance. -/
theorem magnitude_formula_low : (1.057e5 : ℝ) < 0.85 * 126500 := by norm_num

end WikiPhysics.Illuminance
