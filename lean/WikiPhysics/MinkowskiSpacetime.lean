import WikiPhysics.Basic

/-!
# Minkowski spacetime (מרחב מינקובסקי)

Units with c = 1, one space dimension unless stated otherwise.

* A boost with γ²(1 − v²) = 1 preserves t² − x².
* Reversed Cauchy–Schwarz: (t₁t₂ − x₁x₂)² − (t₁² − x₁²)(t₂² − x₂²) = (t₁x₂ − t₂x₁)², so the
  inequality is strict exactly when the vectors are not parallel (u₂ = 2u₁ gives equality).
* Two future timelike vectors have positive product t₁t₂ − x₁x₂ > 0.
* Reversed triangle inequality ‖u + w‖ ≥ ‖u‖ + ‖w‖ for future timelike vectors.
* Twins: 4 light-years out and back at 0.8c — 10 years at home, 6 years for the traveller.
* Hyperbolic stereographic projection: σ⁻¹(u) lies on τ² − x² = R², and the pulled-back metric
  is 4R⁴du²/(R² − u²)² (not 4R²du²/(R² − u²)²: the two differ unless R² = 1).
* Hafele–Keating (1971): measured −59 ns (east), +273 ns (west); combined with the prediction
  uncertainty the bars are ±25 and ±22 ns. Predictions −40 and +275 lie inside; Newtonian
  absolute time (0), flat spacetime alone (−184, +96) and gravity alone (+144, +179) are excluded.
-/

namespace WikiPhysics.MinkowskiSpacetime

open Real

theorem boost_invariant (t x v γ : ℝ) (h : γ ^ 2 * (1 - v ^ 2) = 1) :
    (γ * (t - v * x)) ^ 2 - (γ * (x - v * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * h

theorem reversed_cauchy_identity (t₁ x₁ t₂ x₂ : ℝ) :
    (t₁ * t₂ - x₁ * x₂) ^ 2 - (t₁ ^ 2 - x₁ ^ 2) * (t₂ ^ 2 - x₂ ^ 2) = (t₁ * x₂ - t₂ * x₁) ^ 2 := by
  ring

theorem reversed_cauchy_strict (t₁ x₁ t₂ x₂ : ℝ) (h : t₁ * x₂ - t₂ * x₁ ≠ 0) :
    (t₁ ^ 2 - x₁ ^ 2) * (t₂ ^ 2 - x₂ ^ 2) < (t₁ * t₂ - x₁ * x₂) ^ 2 := by
  have := reversed_cauchy_identity t₁ x₁ t₂ x₂
  have : 0 < (t₁ * x₂ - t₂ * x₁) ^ 2 := by positivity
  linarith

/-- Parallel vectors (u₂ = 2u₁): equality, so "distinct" is not enough for strictness. -/
theorem parallel_equality (t x : ℝ) :
    (t ^ 2 - x ^ 2) * ((2 * t) ^ 2 - (2 * x) ^ 2) = (t * (2 * t) - x * (2 * x)) ^ 2 := by ring

theorem future_product_pos (t₁ x₁ t₂ x₂ : ℝ) (h₁ : |x₁| < t₁) (h₂ : |x₂| < t₂) :
    0 < t₁ * t₂ - x₁ * x₂ := by
  have a := abs_mul x₁ x₂
  have b : x₁ * x₂ ≤ |x₁ * x₂| := le_abs_self _
  have c : |x₁| * |x₂| < t₁ * t₂ := by
    have := abs_nonneg x₁; have := abs_nonneg x₂
    nlinarith
  linarith

theorem reversed_triangle (t₁ x₁ t₂ x₂ : ℝ) (h₁ : |x₁| < t₁) (h₂ : |x₂| < t₂) :
    √(t₁ ^ 2 - x₁ ^ 2) + √(t₂ ^ 2 - x₂ ^ 2) ≤ √((t₁ + t₂) ^ 2 - (x₁ + x₂) ^ 2) := by
  set A := t₁ ^ 2 - x₁ ^ 2
  set B := t₂ ^ 2 - x₂ ^ 2
  set η := t₁ * t₂ - x₁ * x₂
  have hA : 0 ≤ A := by
    have := sq_abs x₁; have := abs_nonneg x₁; nlinarith
  have hB : 0 ≤ B := by
    have := sq_abs x₂; have := abs_nonneg x₂; nlinarith
  have hη : 0 ≤ η := (future_product_pos t₁ x₁ t₂ x₂ h₁ h₂).le
  have hAB : A * B ≤ η ^ 2 := by
    have := reversed_cauchy_identity t₁ x₁ t₂ x₂
    nlinarith [sq_nonneg (t₁ * x₂ - t₂ * x₁)]
  have hsq : √A * √B ≤ η := by
    rw [← Real.sqrt_mul hA B, ← Real.sqrt_sq hη]
    exact Real.sqrt_le_sqrt hAB
  have hN : (t₁ + t₂) ^ 2 - (x₁ + x₂) ^ 2 = A + B + 2 * η := by
    simp only [A, B, η]; ring
  rw [hN, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √A + √B)]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

/-! ## Twins -/

theorem gamma_factor_08 : √(1 - (0.8 : ℝ) ^ 2) = 0.6 := by
  rw [show (1 : ℝ) - 0.8 ^ 2 = 0.6 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Home: 2 × 4/0.8 = 10 years. Traveller: 10 × 0.6 = 6 years. -/
theorem twin_times : 2 * (4 / 0.8 : ℝ) = 10 ∧ 2 * (4 / 0.8 : ℝ) * 0.6 = 6 := by
  constructor <;> norm_num

/-! ## Hyperbolic stereographic projection (n = 1) -/

theorem on_hyperboloid (R u : ℝ) (h : R ^ 2 - u ^ 2 ≠ 0) :
    (R * (R ^ 2 + u ^ 2) / (R ^ 2 - u ^ 2)) ^ 2 - (2 * R ^ 2 * u / (R ^ 2 - u ^ 2)) ^ 2 = R ^ 2 := by
  field_simp; ring

/-- σ(σ⁻¹(u)) = u, with σ(τ, x) = Rx/(R + τ). -/
theorem stereo_inverse (R u : ℝ) (hR : R ≠ 0) (h : R ^ 2 - u ^ 2 ≠ 0) :
    R * (2 * R ^ 2 * u / (R ^ 2 - u ^ 2)) / (R + R * (R ^ 2 + u ^ 2) / (R ^ 2 - u ^ 2)) = u := by
  have h2 : R + R * (R ^ 2 + u ^ 2) / (R ^ 2 - u ^ 2) = 2 * R ^ 3 / (R ^ 2 - u ^ 2) := by
    field_simp; ring
  rw [h2]; field_simp

/-- dx/du = 2R²(R² + u²)/(R² − u²)², dτ/du = 4R³u/(R² − u²)²:
(dx/du)² − (dτ/du)² = 4R⁴/(R² − u²)². -/
theorem pullback_metric (R u : ℝ) (h : R ^ 2 - u ^ 2 ≠ 0) :
    (2 * R ^ 2 * (R ^ 2 + u ^ 2) / (R ^ 2 - u ^ 2) ^ 2) ^ 2 - (4 * R ^ 3 * u / (R ^ 2 - u ^ 2) ^ 2) ^ 2
      = 4 * R ^ 4 / (R ^ 2 - u ^ 2) ^ 2 := by
  field_simp; ring

/-- At R = 2, u = 0 the correct coefficient is 4R⁴/R⁴ = 4, the formula 4R²/R⁴ gives 1. -/
theorem enwiki_formula_wrong : (4 * 2 ^ 4 / (2 ^ 2 - 0 ^ 2) ^ 2 : ℝ) ≠ 4 * 2 ^ 2 / (2 ^ 2 - 0 ^ 2) ^ 2 := by
  norm_num

/-! ## Hafele–Keating -/

axiom east : ℝ
axiom west : ℝ
axiom east_bar : (pm (-59) 25).mem east
axiom west_bar : (pm 273 22).mem west

theorem prediction_within_error_bar :
    (pm (-59) 25).mem (-184 + 144) ∧ (pm 273 22).mem (96 + 179) := by
  unfold Bar.mem pm; norm_num

theorem newton_excluded : ¬ (pm (-59) 25).mem 0 ∧ ¬ (pm 273 22).mem 0 := by
  unfold Bar.mem pm; norm_num

theorem flat_spacetime_alone_excluded : ¬ (pm (-59) 25).mem (-184) ∧ ¬ (pm 273 22).mem 96 := by
  unfold Bar.mem pm; norm_num

theorem gravity_alone_excluded : ¬ (pm (-59) 25).mem 144 ∧ ¬ (pm 273 22).mem 179 := by
  unfold Bar.mem pm; norm_num

end WikiPhysics.MinkowskiSpacetime
