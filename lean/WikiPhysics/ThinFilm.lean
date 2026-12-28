import WikiPhysics.Basic

/-!
# Thin film — שכבה דקה

* `quarter_wave`: with r₁ = (1−n)/(1+n), r₂ = (n−s)/(n+s) the quarter-wave amplitude (r₁ − r₂)/(1 − r₁r₂) equals (s − n²)/(s + n²) up to sign;
  `perfect_layer`: it vanishes for n² = s; `mgf2_reflectance`, `bare_glass`: 1.26 % and 4.26 %.
* `stoney`: the moment balance σ t h/2 = E h³/(12 R) gives σ = E h²/(6 t R).
* `critical_nucleus`: −(4/3)π r³ g + 4π r² γ is stationary at r = 2γ/g.
* `bow`, `stoney_example`, `thermal_stress`, `mismatch`: worked numbers.

**Experimental axiom**: the thickness of a monolayer of oleic acid (the main component of olive oil), 2.0 ± 0.6 nm. The central value is the usual
textbook one and the bar is OURS. `franklin_within_error_bar`: Franklin's pond experiment (1774), a teaspoon (taken as 5 mL) over half an acre,
gives a film inside the bar.

**Not checked:** the gas-kinetic impingement rate, the resistivity of thin copper, the critical thickness.
-/

namespace WikiPhysics.ThinFilm

noncomputable section

theorem quarter_wave (n s : ℝ) (hn : 0 < n) (hs : 0 < s) :
    ((1 - n) / (1 + n) - (n - s) / (n + s)) / (1 - (1 - n) / (1 + n) * ((n - s) / (n + s))) = (s - n ^ 2) / (s + n ^ 2) := by
  have h1 : (1 + n) ≠ 0 := by positivity
  have h2 : (n + s) ≠ 0 := by positivity
  have h3 : (s + n ^ 2) ≠ 0 := by positivity
  have num : (1 - n) / (1 + n) - (n - s) / (n + s) = 2 * (s - n ^ 2) / ((1 + n) * (n + s)) := by
    rw [div_sub_div _ _ h1 h2]; congr 1; ring
  have den : 1 - (1 - n) / (1 + n) * ((n - s) / (n + s)) = 2 * (s + n ^ 2) / ((1 + n) * (n + s)) := by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h1 h2), sub_mul, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]; ring
  rw [num, den, div_div_div_cancel_right₀ (mul_ne_zero h1 h2), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem perfect_layer (n s : ℝ) (h : n ^ 2 = s) : (s - n ^ 2) / (s + n ^ 2) = 0 := by rw [h]; simp

theorem mgf2_reflectance : |((1.52 - 1.38 ^ 2) / (1.52 + 1.38 ^ 2)) ^ 2 - (0.0126 : ℝ)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem bare_glass : |((1.52 - 1) / (1.52 + 1)) ^ 2 - (0.0426 : ℝ)| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

theorem stoney (σ t h E R : ℝ) (ht : t ≠ 0) (hh : h ≠ 0) (hR : R ≠ 0) (m : σ * t * (h / 2) = E * h ^ 3 / (12 * R)) :
    σ = E * h ^ 2 / (6 * t * R) := by
  have h12 : (12 * R) ≠ 0 := mul_ne_zero (by norm_num) hR
  rw [eq_div_iff h12] at m
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) ht) hR)]
  have k : h * (σ * (6 * t * R) - E * h ^ 2) = 0 := by linear_combination m
  rcases mul_eq_zero.mp k with k1 | k1
  · exact absurd k1 hh
  · linarith

theorem stoney_example : |180.5e9 * (525e-6) ^ 2 / (6 * 100e-9 * 200) - (4.146e8 : ℝ)| < 1e6 := by
  rw [abs_lt]; constructor <;> norm_num

theorem bow : (0.1 : ℚ) ^ 2 / (8 * 200) = 6.25e-6 := by norm_num

theorem critical_nucleus (g γ : ℝ) (hg : g ≠ 0) :
    HasDerivAt (fun r : ℝ => 4 * Real.pi * γ * r ^ 2 - 4 / 3 * Real.pi * g * r ^ 3) 0 (2 * γ / g) := by
  have h1 := ((hasDerivAt_pow 2 (2 * γ / g)).const_mul (4 * Real.pi * γ)).sub
    ((hasDerivAt_pow 3 (2 * γ / g)).const_mul (4 / 3 * Real.pi * g))
  convert h1 using 1
  have : g * (2 * γ / g) = 2 * γ := by field_simp
  push_cast
  linear_combination (4 * Real.pi * (2 * γ / g)) * this

theorem thermal_stress : |70e9 / (1 - 0.35) * 20.4e-6 * 300 - (6.59e8 : ℝ)| < 1e6 := by rw [abs_lt]; constructor <;> norm_num

theorem mismatch : |(5.6533 - 5.431) / 5.6533 - (0.0393 : ℝ)| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

axiom monolayer : ℝ
/-- nm; textbook value, our bar -/
axiom monolayer_bar : (pm 2.0 0.6).mem monolayer

/-- 5 mL over half an acre (1 acre = 4046.86 m²), in nm -/
theorem franklin_within_error_bar : (pm 2.0 0.6).mem (5e-6 / (4046.86 / 2) * 1e9) := by
  constructor <;> norm_num [pm]

end

end WikiPhysics.ThinFilm
