import WikiPhysics.Basic

/-!
# Bickley jet — the laminar plane jet

Similarity form: η = y/x^{2/3}, u = 6ν x^{-1/3} F′(η), and F‴ + 2FF″ + 2F′² = 0 integrates twice to
F′ + F² = α², so F = α tanh(αη). The momentum flux M = 72ν²ρ ∫₀^∞ F′² dη = 72ν²ρ α³ ∫₀^∞ sech⁴ξ dξ
= 48ν²ρα³, because ∫₀^∞ sech⁴ξ dξ = ∫₀¹ (1 − t²) dt = 2/3 (with t = tanh ξ).

* No experimental axiom: no measured value of a Bickley-jet quantity with an error bar is used in the
  article. Everything here is mathematics and arithmetic of the similarity solution.
* `sech4_integral`: ∫₀¹ (1 − t²) dt = 2/3.
* `tanh_profile`: if F′ = α²(1 − T²) with F = αT, then F′ + F² = α² (the first integral).
* `momentum_constant`: 72 · (2/3) = 48.
* `coef_xi`, `coef_u`, `coef_v`, `coef_Q`: the numerical prefactors 48^{-1/3} ≈ 0.2752,
  6·48^{-2/3} ≈ 0.4543, 2·48^{-1/3} ≈ 0.5503 and 12·48^{-1/3} ≈ 3.3019, stated as bounds on their
  cubes.
* `exponents`: u_max ∝ x^{-1/3} and width ∝ x^{2/3} give M ∝ u²·width ∝ x⁰ and Q ∝ u·width ∝ x^{1/3}.
* `example_alpha`: for water (ν = 10⁻⁶ m²/s, ρ = 1000 kg/m³) and M = 0.01 N/m,
  α³ = M/(48ν²ρ) = 10⁷/48 and α lies between 59.28 and 59.29.
-/

namespace WikiPhysics.BickleyJet

theorem sech4_integral : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) = 2 / 3 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow 2).intervalIntegrable 0 1)]
  norm_num [integral_pow]

theorem tanh_profile (α T : ℝ) : α ^ 2 * (1 - T ^ 2) + (α * T) ^ 2 = α ^ 2 := by ring

theorem momentum_constant : (72 : ℝ) * (2 / 3) = 48 := by norm_num

/-- 48^{-1/3} ≈ 0.2752: 0.27515³ < 1/48 < 0.27517³. -/
theorem coef_xi : (0.27515 : ℝ) ^ 3 < 1 / 48 ∧ (1 : ℝ) / 48 < 0.27517 ^ 3 := by norm_num

/-- 6·48^{-2/3} ≈ 0.4543: 0.4542³ < 216/48² < 0.4543³. -/
theorem coef_u : (0.4542 : ℝ) ^ 3 < 216 / 48 ^ 2 ∧ (216 : ℝ) / 48 ^ 2 < 0.4543 ^ 3 := by norm_num

/-- 2·48^{-1/3} ≈ 0.5503: 0.5503³ < 8/48 < 0.5504³. -/
theorem coef_v : (0.5503 : ℝ) ^ 3 < 8 / 48 ∧ (8 : ℝ) / 48 < 0.5504 ^ 3 := by norm_num

/-- 12·48^{-1/3} ≈ 3.3019: 3.3019³ < 1728/48 < 3.3020³. -/
theorem coef_Q : (3.3019 : ℝ) ^ 3 < 1728 / 48 ∧ (1728 : ℝ) / 48 < 3.3020 ^ 3 := by norm_num

theorem exponents : 2 * (-1 / 3 : ℚ) + 2 / 3 = 0 ∧ (-1 / 3 : ℚ) + 2 / 3 = 1 / 3 := by norm_num

theorem example_alpha :
    (0.01 : ℝ) / (48 * (1e-6) ^ 2 * 1000) = 1e7 / 48 ∧
    (59.28 : ℝ) ^ 3 < 1e7 / 48 ∧ (1e7 : ℝ) / 48 < 59.29 ^ 3 := by norm_num

end WikiPhysics.BickleyJet
