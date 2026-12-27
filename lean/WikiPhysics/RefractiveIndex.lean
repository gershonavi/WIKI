import Mathlib

/-!
# Refractive index (מקדם השבירה)

Checked:
* `sellmeier_d_sq`: the Sellmeier formula for BK7 glass with the standard catalogue
  coefficients gives, at λ = 0.5876 μm, `1.5167² < n² < 1.5169²`, and `sellmeier_d`:
  `1.5167 < n < 1.5169`.
* **Experimental axiom (catalogue value, our bar).** `nd_catalog`: the catalogue index of BK7 at
  the helium d line is 1.5168; we give it the bar `(1.5167, 1.5169)`, i.e. ±1 in the last digit,
  which is our bar, not a published tolerance. `sellmeier_within_error_bar`: the Sellmeier
  value differs from the catalogue value by less than 0.0002.
* `water_wavelength`, `water_speed`: 532 nm in water (n = 1.333) is 399.1 nm, speed 2.249e8 m/s
  (exact `c`).
* `critical_water`, `critical_diamond`: `sin θ_c = 1/n` for 1.333 and 2.417.
* `fresnel_glass` (`R = 0.04` for n = 1.5) and `fresnel_sum` (`R + T = 1` at normal incidence).
* `prism_sixty`: for a 60° prism `sin(A/2) = 1/2`, so `n = 2 sin((A + D)/2)`.
* `lorentz_solution`: `x = qE / (m(ω₀² − ω² − iγω))` solves the driven damped oscillator.
* `lorentz_lorenz_air`: for air (n − 1 = 2.93e-4, N = 2.6868e25 m⁻³) the volume polarisability
  `3(n² − 1)/((n² + 2) 4π N)` lies between 1.73 and 1.74 Å³; `gladstone_dale_air`: the dilute
  approximation `2(n − 1)/3` differs from `(n² − 1)/(n² + 2)` by less than 0.1 %.
* `absorption_example`: `α = 4πκ/λ` for κ = 0.01, λ = 600 nm lies between 2.094e5 and 2.095e5 m⁻¹.

Not checked: Snell's law itself (Fermat / phase matching), the Kramers–Kronig relations, the
group index and the figure. The air index and number density are inputs, not axioms.
-/

namespace WikiPhysics.RefractiveIndex

noncomputable section

/-- Sellmeier, BK7, `λ` in μm (`l2 = λ²`). -/
def sellBK7 (l2 : ℝ) : ℝ :=
  1 + 1.03961212 * l2 / (l2 - 0.00600069867) + 0.231792344 * l2 / (l2 - 0.0200179144)
    + 1.01046945 * l2 / (l2 - 103.560653)

theorem sellmeier_d_sq :
    (1.5167 : ℝ) ^ 2 < sellBK7 (0.5876 ^ 2) ∧ sellBK7 (0.5876 ^ 2) < (1.5169 : ℝ) ^ 2 := by
  unfold sellBK7; constructor <;> norm_num

theorem sellmeier_d :
    (1.5167 : ℝ) < Real.sqrt (sellBK7 (0.5876 ^ 2)) ∧
      Real.sqrt (sellBK7 (0.5876 ^ 2)) < (1.5169 : ℝ) := by
  obtain ⟨h1, h2⟩ := sellmeier_d_sq
  have a := Real.sqrt_lt_sqrt (by norm_num) h1
  have b := Real.sqrt_lt_sqrt (by linarith [sq_nonneg (1.5167 : ℝ)]) h2
  rw [Real.sqrt_sq (by norm_num)] at a
  rw [Real.sqrt_sq (by norm_num)] at b
  exact ⟨a, b⟩

/-- Catalogue index of BK7 at 587.6 nm (1.5168), with our ±0.0001 bar. -/
axiom nd_catalog : ℝ
axiom nd_catalog_bar : (1.5167 : ℝ) < nd_catalog ∧ nd_catalog < (1.5169 : ℝ)

theorem sellmeier_within_error_bar :
    |Real.sqrt (sellBK7 (0.5876 ^ 2)) - nd_catalog| < (0.0002 : ℝ) := by
  obtain ⟨h1, h2⟩ := sellmeier_d
  obtain ⟨h3, h4⟩ := nd_catalog_bar
  rw [abs_lt]; constructor <;> linarith

theorem water_wavelength : (399.0 : ℝ) < 532 / 1.333 ∧ (532 : ℝ) / 1.333 < 399.2 := by
  constructor <;> norm_num

theorem water_speed : (2.2490e8 : ℝ) < 299792458 / 1.333 ∧ (299792458 : ℝ) / 1.333 < 2.2491e8 := by
  constructor <;> norm_num

theorem critical_water : (0.7501 : ℝ) < 1 / 1.333 ∧ (1 : ℝ) / 1.333 < 0.7502 := by
  constructor <;> norm_num

theorem critical_diamond : (0.4137 : ℝ) < 1 / 2.417 ∧ (1 : ℝ) / 2.417 < 0.4138 := by
  constructor <;> norm_num

theorem fresnel_glass : ((1.5 - 1) / (1.5 + 1) : ℝ) ^ 2 = 0.04 := by norm_num

theorem fresnel_sum (n : ℝ) (hn : 0 < n) :
    ((n - 1) / (n + 1)) ^ 2 + 4 * n / (n + 1) ^ 2 = 1 := by
  have h : n + 1 ≠ 0 := by linarith
  first | (field_simp; ring) | (field_simp; done)

theorem prism_sixty (s : ℝ) : s / Real.sin (Real.pi / 6) = 2 * s := by
  rw [Real.sin_pi_div_six]; ring

theorem lorentz_solution (m q E ω ω0 γ : ℂ) (hm : m ≠ 0)
    (hD : ω0 ^ 2 - ω ^ 2 - Complex.I * γ * ω ≠ 0) :
    m * ((ω0 ^ 2 - ω ^ 2 - Complex.I * γ * ω) *
      (q * E / (m * (ω0 ^ 2 - ω ^ 2 - Complex.I * γ * ω)))) = q * E := by
  generalize ω0 ^ 2 - ω ^ 2 - Complex.I * γ * ω = D at hD ⊢
  have hmD : m * D ≠ 0 := mul_ne_zero hm hD
  calc m * (D * (q * E / (m * D))) = (m * D) * (q * E / (m * D)) := by ring
    _ = q * E := mul_div_cancel₀ (q * E) hmD

/-- `3(n² − 1)/((n² + 2) N)` for air; divided by `4π` it is the volume polarisability. -/
def vAir : ℝ := 3 * (1.000293 ^ 2 - 1) / ((1.000293 ^ 2 + 2) * 2.6868e25)

theorem lorentz_lorenz_air :
    (1.73e-30 : ℝ) < vAir / (4 * Real.pi) ∧ vAir / (4 * Real.pi) < (1.74e-30 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have hv : (2.180e-29 : ℝ) < vAir ∧ vAir < (2.182e-29 : ℝ) := by
    unfold vAir; constructor <;> norm_num
  obtain ⟨hv1, hv2⟩ := hv
  have hy : vAir / (4 * Real.pi) * (4 * Real.pi) = vAir := by
    have h4 : (4 * Real.pi) ≠ 0 := by positivity
    first | (field_simp; done) | (field_simp; ring) | exact div_mul_cancel₀ _ h4
  generalize vAir / (4 * Real.pi) = y at hy ⊢
  generalize vAir = v at hy hv1 hv2
  constructor <;> nlinarith

theorem gladstone_dale_air :
    |2 * (1.000293 - 1) / 3 - ((1.000293 : ℝ) ^ 2 - 1) / (1.000293 ^ 2 + 2)|
      < 0.001 * (((1.000293 : ℝ) ^ 2 - 1) / (1.000293 ^ 2 + 2)) := by
  rw [abs_lt]; constructor <;> norm_num

theorem absorption_example :
    (2.094e5 : ℝ) < 4 * Real.pi * 0.01 / 600e-9 ∧ 4 * Real.pi * 0.01 / 600e-9 < (2.095e5 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e : 4 * Real.pi * 0.01 / 600e-9 = Real.pi * (4 * 0.01 / 600e-9) := by ring
  rw [e]; constructor <;> nlinarith

end

end WikiPhysics.RefractiveIndex
