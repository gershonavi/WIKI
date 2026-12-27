import Mathlib

/-!
# Prandtl number (מספר פרנדטל)

* **Measured values (axioms; the bars are ours, values from memory).**
  - The Prandtl number of argon gas near 300 K, from tabulated viscosity, conductivity and
    heat capacity (about 0.667): axiom in `[0.655, 0.680]`.
  - The Prandtl number of nitrogen gas near 300 K (about 0.716): axiom in `[0.705, 0.725]`.
  Both values and both bars are quoted from memory and the bars are **ours**.
* **Theory vs experiment.**
  - `eucken_formula`: Eucken's relation `k = μ(c_v + 9R/(4M))` with `c_p = γ c_v`,
    `c_p − c_v = R/M` gives `Pr = 4γ/(9γ − 5)`.
  - `argon_within_error_bar`: for a monatomic gas (`γ = 5/3`) this is `2/3`, inside the argon bar.
  - `nitrogen_outside_error_bar`: for a diatomic gas (`γ = 7/5`) it is `28/38 ≈ 0.737`, **above**
    the nitrogen bar: the simple Eucken correction overestimates Pr of diatomic gases by about 3%.
* **Exact algebra.** `thermal_layer_scaling`: from `δ_T³ = αxδ/U` and `δ² = νx/U`,
  `(δ_T/δ)³ = α/ν = 1/Pr`.
* **Numbers.** `Pr = c_p μ / k` for air (0.708), water (5.83), engine oil (≈ 6400) and mercury
  (0.0248) from the tabulated properties quoted in the article (given numbers); the flat-plate
  example: `Re ≈ 1.573 × 10⁵`, `√Re ≈ 396.65`, `0.8913³ ≈ 0.708`, `Nu ≈ 117.4`,
  `h ≈ 6.16 W/(m² K)`, `δ ≈ 6.30 mm`, `δ_T ≈ 7.07 mm`.
* **Not checked.** The Blasius and Pohlhausen solutions, the coefficient 0.332 and the
  figure are not formalised.
-/

namespace WikiPhysics.PrandtlNumber

noncomputable section

theorem eucken_formula (cv γ : ℝ) (hcv : 0 < cv) (h : 9 * γ - 5 ≠ 0) :
    (γ * cv) / (cv + 9 / 4 * (γ * cv - cv)) = 4 * γ / (9 * γ - 5) := by
  have h2 : cv + 9 / 4 * (γ * cv - cv) = cv * (9 * γ - 5) / 4 := by ring
  rw [h2]
  have : cv ≠ 0 := ne_of_gt hcv
  first | (field_simp; ring) | field_simp

def euckenPr (γ : ℝ) : ℝ := 4 * γ / (9 * γ - 5)

theorem monatomic : euckenPr (5 / 3) = 2 / 3 := by unfold euckenPr; norm_num
theorem diatomic : euckenPr (7 / 5) = 28 / 38 := by unfold euckenPr; norm_num

axiom Pr_argon : ℝ
axiom Pr_argon_bar : 0.655 ≤ Pr_argon ∧ Pr_argon ≤ 0.680
axiom Pr_nitrogen : ℝ
axiom Pr_nitrogen_bar : 0.705 ≤ Pr_nitrogen ∧ Pr_nitrogen ≤ 0.725

theorem argon_within_error_bar : 0.655 ≤ euckenPr (5 / 3) ∧ euckenPr (5 / 3) ≤ 0.680 := by
  rw [monatomic]; constructor <;> norm_num

theorem nitrogen_outside_error_bar : 0.725 < euckenPr (7 / 5) := by
  rw [diatomic]; norm_num

theorem thermal_layer_scaling (dT d α ν x U : ℝ) (hd : d ≠ 0) (hν : ν ≠ 0) (hx : x ≠ 0) (hU : U ≠ 0)
    (h1 : dT ^ 3 = α * x * d / U) (h2 : d ^ 2 = ν * x / U) :
    (dT / d) ^ 3 = α / ν := by
  rw [div_pow, h1]
  have h3 : d ^ 3 = d * (ν * x / U) := by rw [← h2]; ring
  rw [h3]
  first | (field_simp; ring) | field_simp

/-- `Pr = c_p μ / k` with tabulated values near 300 K. -/
theorem air : 0.708 < (1007 : ℝ) * 1.846e-5 / 0.02624 ∧ (1007 : ℝ) * 1.846e-5 / 0.02624 < 0.709 := by
  constructor <;> norm_num
theorem water : 5.82 < (4179 : ℝ) * 8.55e-4 / 0.613 ∧ (4179 : ℝ) * 8.55e-4 / 0.613 < 5.84 := by
  constructor <;> norm_num
theorem oil : 6390 < (1909 : ℝ) * 0.486 / 0.145 ∧ (1909 : ℝ) * 0.486 / 0.145 < 6410 := by
  constructor <;> norm_num
theorem mercury : 0.0248 < (139.3 : ℝ) * 1.523e-3 / 8.54 ∧ (139.3 : ℝ) * 1.523e-3 / 8.54 < 0.0249 := by
  constructor <;> norm_num

/-- Flat plate in air: `U = 5 m/s`, `x = 0.5 m`, `ν = 1.589 × 10⁻⁵ m²/s`. -/
theorem plate_Re : 157300 < (5 : ℝ) * 0.5 / 1.589e-5 ∧ (5 : ℝ) * 0.5 / 1.589e-5 < 157400 := by
  constructor <;> norm_num
theorem plate_sqrtRe : 157300 < (396.65 : ℝ) ^ 2 ∧ (396.65 : ℝ) ^ 2 < 157400 := by
  constructor <;> norm_num
theorem plate_cuberoot : 0.708 < (0.8913 : ℝ) ^ 3 ∧ (0.8913 : ℝ) ^ 3 < 0.7082 := by
  constructor <;> norm_num
theorem plate_Nu : 117.3 < (0.332 : ℝ) * 396.65 * 0.8913 ∧ (0.332 : ℝ) * 396.65 * 0.8913 < 117.5 := by
  constructor <;> norm_num
theorem plate_h : 6.15 < (117.37 : ℝ) * 0.02624 / 0.5 ∧ (117.37 : ℝ) * 0.02624 / 0.5 < 6.17 := by
  constructor <;> norm_num
theorem plate_delta : 6.29e-3 < (5 : ℝ) * 0.5 / 396.65 ∧ (5 : ℝ) * 0.5 / 396.65 < 6.31e-3 := by
  constructor <;> norm_num
theorem plate_deltaT : 7.06e-3 < (6.303e-3 : ℝ) / 0.8913 ∧ (6.303e-3 : ℝ) / 0.8913 < 7.08e-3 := by
  constructor <;> norm_num

end

end WikiPhysics.PrandtlNumber
