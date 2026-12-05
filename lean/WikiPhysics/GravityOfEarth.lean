import WikiPhysics.Basic

/-!
# Gravity of Earth

Checks for the Hebrew article "כבידת כדור הארץ":

* the four forms of the GRS 80 latitude series are the same polynomial (with `s = sin²φ`,
  `sin² 2φ = 4s(1 − s)`, `cos²φ = 1 − s`);
* the WGS 84 closed formula (Somigliana) gives exactly `G_e` at the equator and `G_p` at the poles;
* between latitude 0 and 61° (s ≤ 0.77) sea-level gravity rises by less than 0.04 m/s², i.e. less than
  0.42 % — so the 0.5 % quoted for Helsinki/Anchorage against Kuala Lumpur is too large;
* the centrifugal reduction at the equator `ω²a` is 0.0339 m/s² (0.35 %);
* altitude: `1 − (R/(R+h))² ≤ 2h/R`; 30,000 ft gives 0.28–0.29 %; 400 km gives 88.5 %;
* depth: uniform density gives `g(1 − d/R)`; for a linearly decreasing density the enclosed mass is the
  integral `∫ 4πx²(ρ₀ − Δx/R)`, giving `g(r) = (4π/3)Gρ₀r − πGΔr²/R`, with its maximum at `r = 2ρ₀R/(3Δ)`;
* `GM/r²` with G = 6.67e-11, M = 5.98e24, r = 6.38e6 is 9.79–9.80 m/s²;
* mean density `3g/(4πGR)` is 5.50–5.52 g/cm³;
* with the measured `GM = (3.986004418 ± 0.000000008) × 10¹⁴ m³/s²` (an axiom with an error bar),
  the first-order equatorial gravity `GM/a² (1 + 3J₂/2) − ω²a` is within 0.0001 m/s² of the GRS 80 value
  9.780327.
-/

namespace WikiPhysics.GravityOfEarth

open WikiPhysics

/-! ### The GRS 80 series -/

theorem series_sin4 (A B s : ℝ) :
    1 + A * s - B * (4 * s * (1 - s)) = 1 + (A - 4 * B) * s + 4 * B * s ^ 2 := by ring

theorem coeffs_sin4 : (0.0053024 : ℝ) - 4 * 0.0000058 = 0.0052792 ∧ (4 : ℝ) * 0.0000058 = 0.0000232 := by
  norm_num

/-- In terms of `C = cos²φ = 1 − s`. -/
theorem series_cos (A B C : ℝ) :
    1 + (A - 4 * B) * (1 - C) + 4 * B * (1 - C) ^ 2 = (1 + A) - (A + 4 * B) * C + 4 * B * C ^ 2 := by ring

theorem coeffs_cos : (1 : ℝ) + 0.0053024 = 1.0053024 ∧ (0.0053024 : ℝ) + 4 * 0.0000058 = 0.0053256 := by
  norm_num

/-- In terms of `c₂ = cos 2φ`: `s = (1 − c₂)/2`, `sin² 2φ = 1 − c₂²`. -/
theorem series_cos2 (A B c₂ : ℝ) :
    1 + A * ((1 - c₂) / 2) - B * (1 - c₂ ^ 2) = (1 + A / 2 - B) - A / 2 * c₂ + B * c₂ ^ 2 := by ring

theorem coeffs_cos2 : (1 : ℝ) + 0.0053024 / 2 - 0.0000058 = 1.0026454 ∧ (0.0053024 : ℝ) / 2 = 0.0026512 := by
  norm_num

/-! ### Somigliana (WGS 84) -/

/-- At the pole (`s = 1`) the closed formula returns `G_p` exactly. -/
theorem somigliana_pole (a b Ge Gp : ℝ) (ha : 0 < a) (hb : 0 < b) (hGe : 0 < Ge) :
    Ge * (1 + (b * Gp - a * Ge) / (a * Ge)) / Real.sqrt (1 - (1 - (b / a) ^ 2)) = Gp := by
  have h : 1 - (1 - (b / a) ^ 2) = (b / a) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]
  field_simp <;> ring

/-- At the equator (`s = 0`) it returns `G_e`. -/
theorem somigliana_equator (Ge k e2 : ℝ) : Ge * (1 + k * 0) / Real.sqrt (1 - e2 * 0) = Ge := by
  simp

/-! ### Latitude -/

/-- Up to latitude 61° (`s ≤ 0.77`) gravity rises by less than 0.04 m/s² above the equator. -/
theorem rise_to_61 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 0.77) :
    9.780327 * (1 + 0.0053024 * s - 0.0000058 * (4 * s * (1 - s))) - 9.780327 < (0.04 : ℝ) := by
  nlinarith

/-- 0.04 m/s² is less than 0.42 % of 9.78 m/s². -/
theorem rise_percent : (0.04 : ℝ) / 9.78 < 0.0042 := by norm_num

/-- Pole minus equator in the series: 0.0519 m/s², 0.53 %. -/
theorem pole_equator : (0.0518 : ℝ) < 9.780327 * 0.0053024 ∧ 9.780327 * (0.0053024 : ℝ) < 0.0519 := by
  norm_num

/-- Centrifugal acceleration at the equator, `ω²a`. -/
theorem centrifugal : (0.0339 : ℝ) < (7.292115e-5) ^ 2 * 6378137 ∧ (7.292115e-5 : ℝ) ^ 2 * 6378137 < 0.0340 ∧
    (7.292115e-5 : ℝ) ^ 2 * 6378137 / 9.78 < 0.0035 := by
  norm_num

/-! ### Altitude -/

theorem decrease_le (R h : ℝ) (hR : 0 < R) (hh : 0 ≤ h) : 1 - (R / (R + h)) ^ 2 ≤ 2 * h / R := by
  have hRh : 0 < R + h := by linarith
  rw [div_pow, one_sub_div (by positivity), div_le_div_iff₀ (by positivity) hR]
  nlinarith [mul_nonneg hh hR.le, mul_nonneg (mul_nonneg hh hh) hh, mul_nonneg (mul_nonneg hh hh) hR.le]

/-- 30,000 ft = 9.144 km (R = 6371.00877 km). -/
theorem thirty_thousand_feet : (0.0028 : ℝ) < 1 - (6371.00877 / (6371.00877 + 9.144)) ^ 2 ∧
    1 - (6371.00877 / (6371.00877 + 9.144)) ^ 2 < (0.0029 : ℝ) := by
  norm_num

/-- The ISS altitude, 400 km. -/
theorem iss : (0.885 : ℝ) < (6371.00877 / (6371.00877 + 400)) ^ 2 ∧
    (6371.00877 / (6371.00877 + 400)) ^ 2 < (0.886 : ℝ) := by
  norm_num

/-! ### Depth -/

/-- Uniform density: `g(R − d) = g(R)(1 − d/R)`. -/
theorem uniform_depth (G ρ R d : ℝ) (hR : R ≠ 0) :
    4 * Real.pi / 3 * G * ρ * (R - d) = (4 * Real.pi / 3 * G * ρ * R) * (1 - d / R) := by
  field_simp

/-- Enclosed mass of a linearly decreasing density `ρ₀ − Δx/R`. -/
theorem linear_mass (ρ₀ Δ R r : ℝ) (hR : R ≠ 0) :
    ∫ x in (0 : ℝ)..r, 4 * Real.pi * x ^ 2 * (ρ₀ - Δ * x / R) =
      4 * Real.pi * (ρ₀ * r ^ 3 / 3 - Δ * r ^ 4 / (4 * R)) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun x => 4 * Real.pi * (ρ₀ * x ^ 3 / 3 - Δ * x ^ 4 / (4 * R)))
        (4 * Real.pi * x ^ 2 * (ρ₀ - Δ * x / R)) x := by
    intro x _
    have h3 := ((hasDerivAt_pow 3 x).const_mul ρ₀).div_const 3
    have h4 := ((hasDerivAt_pow 4 x).const_mul Δ).div_const (4 * R)
    have := (h3.sub h4).const_mul (4 * Real.pi)
    refine this.congr_deriv ?_
    push_cast
    field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- `g = GM(r)/r²` for the linear model. -/
theorem linear_g (G ρ₀ Δ R r : ℝ) (hR : R ≠ 0) (hr : r ≠ 0) :
    G * (4 * Real.pi * (ρ₀ * r ^ 3 / 3 - Δ * r ^ 4 / (4 * R))) / r ^ 2 =
      4 * Real.pi / 3 * G * ρ₀ * r - Real.pi * G * Δ * r ^ 2 / R := by
  field_simp <;> ring

/-- The derivative of the linear-model `g` vanishes at `r = 2ρ₀R/(3Δ)`. -/
theorem linear_max (G ρ₀ Δ R : ℝ) (hR : R ≠ 0) (hΔ : Δ ≠ 0) :
    4 * Real.pi / 3 * G * ρ₀ - 2 * Real.pi * G * Δ * (2 * ρ₀ * R / (3 * Δ)) / R = 0 := by
  field_simp <;> ring

/-! ### Numbers -/

theorem g_estimate : (9.79 : ℝ) < 6.67e-11 * 5.98e24 / 6.38e6 ^ 2 ∧ 6.67e-11 * 5.98e24 / 6.38e6 ^ 2 < (9.80 : ℝ) := by
  norm_num

/-- Mean density `3g/(4πGR)` in kg/m³. -/
theorem mean_density : (5500 : ℝ) < 3 * 9.80665 / (4 * Real.pi * 6.674e-11 * 6.371e6) ∧
    3 * 9.80665 / (4 * Real.pi * 6.674e-11 * 6.371e6) < (5520 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Geocentric gravitational constant from satellite laser ranging, m³/s². -/
axiom GM_meas : ℝ
axiom GM_meas_bar : (pm 3.986004418e14 8e5).mem GM_meas

/-- First-order equatorial gravity is within 0.0001 m/s² of GRS 80 for every `GM` in the error bar. -/
theorem equator_within (GM : ℝ) (h : (pm 3.986004418e14 8e5).mem GM) :
    |GM / 6378137 ^ 2 * (1 + 1.5 * 1.08263e-3) - (7.292115e-5) ^ 2 * 6378137 - 9.780327| < (0.0001 : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  simp only [pm] at h1 h2
  rw [abs_lt]
  constructor <;> nlinarith

theorem equator_within_meas :
    |GM_meas / 6378137 ^ 2 * (1 + 1.5 * 1.08263e-3) - (7.292115e-5) ^ 2 * 6378137 - 9.780327| < (0.0001 : ℝ) :=
  equator_within GM_meas GM_meas_bar

end WikiPhysics.GravityOfEarth
