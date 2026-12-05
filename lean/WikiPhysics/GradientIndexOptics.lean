import WikiPhysics.Basic

/-!
# Gradient-index optics

Checks for the Hebrew article "אופטיקה של מקדם שבירה מדורג":

* in a layered medium `n(y)`, the Beltrami identity for `L = n √(1 + y'²)` gives the conserved
  quantity `n/√(1 + y'²) = n cos θ` — Snell's law for continuous media;
* paraxial rays in `n = n₀(1 − A r²/2)` obey `r'' = −A r`: `r = r₀ cos(k z) + s sin(k z)` with
  `k = √A` (two genuine derivatives); the quarter pitch `π/(2k)` brings every parallel ray to the
  axis; `A = 0.25 mm⁻²` gives a pitch `4π ≈ 12.57 mm`;
* mirage: the critical grazing angle `θ = √(2Δn)` for `Δn = 1.6 × 10⁻⁵` is 5.6–5.7 mrad, and an
  eye 1.6 m above the road sees the mirage from about 280 m;
* the setting Sun: 34′ of refraction at 15′ per minute is about 2.3 minutes;
* modal dispersion over 1 km (n₁ = 1.48, Δ = 1 %): step index 49–50 ns, parabolic 0.24–0.25 ns,
  optimal profile ≈ 62 ps — 8/Δ = 800 times less than step index;
* Fresnel reflection of glass (n = 1.5) at normal incidence: 4 %;
* Luneburg lens `n = √(2 − r²)`: √2 at the centre, 1 on the surface; Maxwell fish-eye
  `n₀/(1 + r²/R²)`: half its central value on `r = R`.
-/

namespace WikiPhysics.GradientIndexOptics

open WikiPhysics

/-- Beltrami identity for `L(y, p) = n √(1 + p²)`: `L − p ∂L/∂p = n/√(1 + p²)`. -/
theorem beltrami (n p : ℝ) :
    n * Real.sqrt (1 + p ^ 2) - p * (n * p / Real.sqrt (1 + p ^ 2)) = n / Real.sqrt (1 + p ^ 2) := by
  have hpos : 0 < Real.sqrt (1 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  field_simp
  linear_combination n * hsq

/-- First derivative of the paraxial ray `r(z) = r₀ cos(kz) + s sin(kz)`. -/
theorem ray_first (r0 s k z : ℝ) :
    HasDerivAt (fun z => r0 * Real.cos (k * z) + s * Real.sin (k * z))
      (-r0 * k * Real.sin (k * z) + s * k * Real.cos (k * z)) z := by
  have h1 := ((hasDerivAt_id' z).const_mul k).cos
  have h2 := ((hasDerivAt_id' z).const_mul k).sin
  exact ((h1.const_mul r0).add (h2.const_mul s)).congr_deriv (by ring)

/-- Second derivative: `r'' = −k² r`, the paraxial ray equation with `k² = A`. -/
theorem ray_second (r0 s k z : ℝ) :
    HasDerivAt (fun z => -r0 * k * Real.sin (k * z) + s * k * Real.cos (k * z))
      (-(k ^ 2) * (r0 * Real.cos (k * z) + s * Real.sin (k * z))) z := by
  have h1 := ((hasDerivAt_id' z).const_mul k).sin
  have h2 := ((hasDerivAt_id' z).const_mul k).cos
  exact ((h1.const_mul (-r0 * k)).add (h2.const_mul (s * k))).congr_deriv (by ring)

/-- Quarter pitch: a ray entering parallel to the axis (`s = 0`) crosses the axis at
`z = π/(2k)`. -/
theorem quarter_pitch (r0 k : ℝ) (hk : k ≠ 0) : r0 * Real.cos (k * (Real.pi / (2 * k))) = 0 := by
  have : k * (Real.pi / (2 * k)) = Real.pi / 2 := by field_simp
  rw [this, Real.cos_pi_div_two, mul_zero]

/-- `A = 0.25 mm⁻²`: `√A = 0.5`, pitch `2π/0.5 = 4π`, between 12.56 and 12.57 mm. -/
theorem pitch_example : Real.sqrt 0.25 = 0.5 ∧ 12.56 < 2 * Real.pi / 0.5 ∧ 2 * Real.pi / 0.5 < 12.57 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  refine ⟨?_, ?_, ?_⟩
  · rw [show (0.25 : ℝ) = 0.5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [show 2 * Real.pi / 0.5 = 4 * Real.pi by ring]; linarith
  · rw [show 2 * Real.pi / 0.5 = 4 * Real.pi by ring]; linarith

/-! ## Mirage and the setting Sun -/

/-- Index of air `1 + 2.93 × 10⁻⁴ · 273.15/T`: between 30 °C and 50 °C, `Δn ≈ 1.6 × 10⁻⁵`. -/
theorem mirage_dn : (1.5e-5 : ℝ) < 2.93e-4 * 273.15 / 303.15 - 2.93e-4 * 273.15 / 323.15 ∧
    (2.93e-4 : ℝ) * 273.15 / 303.15 - 2.93e-4 * 273.15 / 323.15 < 1.7e-5 := by norm_num

/-- `cos θ = 1 − θ²/2 = 1 − Δn` gives `θ² = 2Δn`; for `Δn = 1.6 × 10⁻⁵`, `θ` is between 5.6 and
5.7 mrad, and `1.6 m / θ` is between 280 and 286 m. -/
theorem mirage_angle : (0.0056 : ℝ) ^ 2 < 2 * 1.6e-5 ∧ 2 * 1.6e-5 < (0.0057 : ℝ) ^ 2 ∧
    (280 : ℝ) < 1.6 / 0.0057 ∧ (1.6 : ℝ) / 0.0056 < 286 := by norm_num

theorem sunset_minutes : (34 : ℝ) / 15 = 34 / 15 ∧ (2.2 : ℝ) < 34 / 15 ∧ (34 : ℝ) / 15 < 2.3 := by norm_num

/-! ## Graded-index fibres -/

/-- Over 1 km with `n₁ = 1.48`, `Δ = 0.01`: step index `L n₁ Δ / c`, parabolic `L n₁ Δ²/(2c)`,
optimal `L n₁ Δ²/(8c)` (seconds). -/
theorem modal_dispersion :
    49e-9 < 1000 * 1.48 * 0.01 / c ∧ 1000 * 1.48 * 0.01 / c < 50e-9 ∧
    0.24e-9 < 1000 * 1.48 * 0.01 ^ 2 / (2 * c) ∧ 1000 * 1.48 * 0.01 ^ 2 / (2 * c) < 0.25e-9 ∧
    61e-12 < 1000 * 1.48 * 0.01 ^ 2 / (8 * c) ∧ 1000 * 1.48 * 0.01 ^ 2 / (8 * c) < 62e-12 := by
  unfold c; norm_num

/-- The improvement factor `(LnΔ/c)/(LnΔ²/8c) = 8/Δ`. -/
theorem improvement (L n Δ c : ℝ) (hL : L ≠ 0) (hn : n ≠ 0) (hΔ : Δ ≠ 0) (hc : c ≠ 0) :
    (L * n * Δ / c) / (L * n * Δ ^ 2 / (8 * c)) = 8 / Δ := by
  field_simp <;> ring

/-! ## Reflection, Luneburg, Maxwell -/

theorem fresnel_glass : ((1.5 - 1) / (1.5 + 1) : ℝ) ^ 2 = 0.04 := by norm_num

theorem luneburg_ends : Real.sqrt (2 - 0 ^ 2) = Real.sqrt 2 ∧ Real.sqrt (2 - 1 ^ 2) = 1 := by
  constructor
  · norm_num
  · norm_num

theorem maxwell_fisheye (n0 R : ℝ) (hR : R ≠ 0) : n0 / (1 + (R / R) ^ 2) = n0 / 2 := by
  rw [div_self hR]; norm_num

end WikiPhysics.GradientIndexOptics
