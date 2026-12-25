import WikiPhysics.Basic

/-!
# Hopping conduction (הולכה בקפיצות)

No experimental axiom. The density of localized states `g = 6.24 × 10⁴³ J⁻¹ m⁻³`
(10¹⁹ eV⁻¹ cm⁻³) and the localization length ξ = 10 nm are input numbers.

Exact checks (Mott's optimisation of `f(R) = A R + B/R³`, `A = 2/ξ`, `B = 3/(4π g k_B T)`):
* at `R*⁴ = 3B/A` the derivative `A − 3B/R*⁴` vanishes;
* there `B/R*³ = (A/3) R*`, so the minimal exponent is `f(R*) = (4/3) A R*`;
* it is a minimum: `f(R) ≥ f(R*)` for all `R > 0` (from `(R − R*)²(3R² + 2RR* + R*²) ≥ 0`);
* Mott's constant: `(4/3)⁴ · 2⁴ · 9/(8π)` is between 18.10 and 18.11, so `T₀ ≈ 18.1/(k_B g ξ³)`;
* Efros–Shklovskii: the same optimisation with `W ∝ 1/R` (Coulomb gap) gives
  `f(R*) = 2√(AB')` for `f = AR + B'/R`.
-/

namespace WikiPhysics.HoppingConduction

open Real

theorem stationary (A B R : ℝ) (hR : R ≠ 0) (h : R ^ 4 = 3 * B / A) (hA : A ≠ 0) (hB : B ≠ 0) :
    A - 3 * B / R ^ 4 = 0 := by
  rw [h]; field_simp <;> ring

theorem optimum_value (A B R : ℝ) (hR : R ≠ 0) (hA : A ≠ 0) (h : R ^ 4 = 3 * B / A) :
    A * R + B / R ^ 3 = 4 / 3 * (A * R) := by
  have hB : B = A * R ^ 4 / 3 := by
    rw [h]; field_simp
  rw [hB]
  field_simp <;> ring

theorem is_minimum (A R s : ℝ) (hA : 0 < A) (hR : 0 < R) (hs : 0 < s) :
    4 / 3 * (A * s) ≤ A * R + (A * s ^ 4 / 3) / R ^ 3 := by
  have key : 0 ≤ (R - s) ^ 2 * (3 * R ^ 2 + 2 * R * s + s ^ 2) := by positivity
  have hR3 : 0 < R ^ 3 := by positivity
  rw [← sub_nonneg]
  have : A * R + (A * s ^ 4 / 3) / R ^ 3 - 4 / 3 * (A * s) =
      A / 3 * ((R - s) ^ 2 * (3 * R ^ 2 + 2 * R * s + s ^ 2)) / R ^ 3 := by
    field_simp <;> ring
  rw [this]
  positivity

theorem mott_constant :
    18.10 < (4 / 3 : ℝ) ^ 4 * 2 ^ 4 * 9 / (8 * π) ∧ (4 / 3 : ℝ) ^ 4 * 2 ^ 4 * 9 / (8 * π) < 18.11 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem efros_shklovskii (A B R : ℝ) (hA : 0 < A) (hB : 0 < B) (hR : R = Real.sqrt (B / A)) :
    A * R + B / R = 2 * Real.sqrt (A * B) := by
  have hBA : 0 < B / A := div_pos hB hA
  have hs : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr hBA
  have hsq : Real.sqrt (B / A) ^ 2 = B / A := Real.sq_sqrt hBA.le
  have hA' : A ≠ 0 := hA.ne'
  have hAB : Real.sqrt (A * B) = A * Real.sqrt (B / A) := by
    rw [show A * B = A ^ 2 * (B / A) by field_simp <;> ring, Real.sqrt_mul (sq_nonneg A),
      Real.sqrt_sq hA.le]
  have hB' : B = A * Real.sqrt (B / A) ^ 2 := by
    rw [hsq]; field_simp
  rw [hR, hAB]
  have hs' : Real.sqrt (B / A) ≠ 0 := hs.ne'
  calc A * Real.sqrt (B / A) + B / Real.sqrt (B / A)
      = A * Real.sqrt (B / A) + A * Real.sqrt (B / A) ^ 2 / Real.sqrt (B / A) := by
        rw [← hB']
    _ = 2 * (A * Real.sqrt (B / A)) := by field_simp <;> ring

end WikiPhysics.HoppingConduction
