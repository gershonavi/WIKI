import WikiPhysics.Basic

/-!
# Boundary layer thickness (עובי שכבת הגבול)

**No experimental axiom**: the article's numbers are the Blasius similarity
solution (numerical, `f''(0) = 0.33206` taken as input) and the momentum-integral
approximations; no single measured value with an error bar is compared.

Checks (the profile integrals as polynomial identities plus antiderivatives
evaluated at the limits — the integration step itself is not formalised):
* parabolic profile `2η − η²`: `δ*/δ = ∫₀¹ (1 − 2η + η²) = 1/3`,
  `θ/δ = ∫₀¹ (2η − 5η² + 4η³ − η⁴) = 2/15`, `H = 5/2`;
* the momentum integral `(2/15) δ δ' = 2ν/U` integrates to `δ² = 30 ν x/U`, and
  `√30` lies between 5.477 and 5.478, so `θ = (2/15)√30` is between 0.730 and 0.731;
* the 1/7 power law: `1 − 7/8 = 1/8`, `7/8 − 7/9 = 7/72`, `H = 9/7`;
* Blasius: `c_f = 2 · 0.33206 = 0.66412`;
* worked example: `Re_x = 10/1.5e-5`, and `δ₉₉ = 4.91/√Re_x` between 6.0 and
  6.02 mm (with `√Re_x` bounds 816.4–816.6).
-/

namespace WikiPhysics.BoundaryLayerThickness

open WikiPhysics

/-- Antiderivative of `1 − 2η + η²` is `η − η² + η³/3`; evaluated on `[0, 1]`. -/
theorem parabolic_displacement :
    ((1:ℝ) - 1 ^ 2 + 1 ^ 3 / 3) - (0 - 0 ^ 2 + 0 ^ 3 / 3) = 1 / 3 := by norm_num

/-- Antiderivative of `2η − 5η² + 4η³ − η⁴` is `η² − 5η³/3 + η⁴ − η⁵/5`; on `[0, 1]`. -/
theorem parabolic_momentum :
    ((1:ℝ) ^ 2 - 5 * 1 ^ 3 / 3 + 1 ^ 4 - 1 ^ 5 / 5) - (0 ^ 2 - 5 * 0 ^ 3 / 3 + 0 ^ 4 - 0 ^ 5 / 5)
      = 2 / 15 := by norm_num

theorem parabolic_integrand (η : ℝ) :
    (2 * η - η ^ 2) * (1 - (2 * η - η ^ 2)) = 2 * η - 5 * η ^ 2 + 4 * η ^ 3 - η ^ 4 := by ring

theorem parabolic_shape : (1 / 3 : ℝ) / (2 / 15) = 5 / 2 := by norm_num

/-- `d(δ²)/dx = 2 δ δ' = 30 ν/U` from `(2/15) δ δ' = 2ν/U`. -/
theorem momentum_integral (δ δ' ν U : ℝ) (h : 2 / 15 * δ * δ' = 2 * ν / U) :
    2 * δ * δ' = 30 * ν / U := by
  calc 2 * δ * δ' = 15 * (2 / 15 * δ * δ') := by ring
    _ = 15 * (2 * ν / U) := by rw [h]
    _ = 30 * ν / U := by ring

theorem sqrt30 : 5.477 < Real.sqrt 30 ∧ Real.sqrt 30 < 5.478 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem theta_parabolic : 0.730 < 2 / 15 * Real.sqrt 30 ∧ 2 / 15 * Real.sqrt 30 < 0.731 := by
  obtain ⟨a, b⟩ := sqrt30
  constructor <;> linarith

theorem seventh_power : (1:ℚ) - 7 / 8 = 1 / 8 ∧ (7:ℚ) / 8 - 7 / 9 = 7 / 72 ∧
    ((1:ℚ) / 8) / (7 / 72) = 9 / 7 := by norm_num

theorem blasius_cf : (2:ℝ) * 0.33206 = 0.66412 := by norm_num

theorem example_delta99 (s : ℝ) (hs : 0 < s) (h2 : s ^ 2 = 10 / 1.5e-5) :
    0.0060 < 4.91 / s ∧ 4.91 / s < 0.00602 := by
  have s1 : 816.4 < s := by nlinarith
  have s2 : s < 816.6 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

end WikiPhysics.BoundaryLayerThickness
