import WikiPhysics.Basic

/-!
# Moyal distribution (התפלגות מויאל)

**No experimental axiom**: a probability distribution (approximation to Landau's
straggling function); the checks are of its derivations.

Checks:
* `change_of_variable`: with `u = e^{−λ}`, the Moyal density times `|dλ/du| = 1/u`
  equals the χ²₁ density: `exp(−(λ + u)/2)/u = u^{−1/2} e^{−u/2}` when
  `e^{−λ/2} = u^{1/2}` (algebraic form with `r = √u`, `r² = u`);
* `mode`: `d/dλ (λ + e^{−λ}) = 1 − e^{−λ}` vanishes at `λ = 0` (derivative computed);
* `mean_value`: `γ + ln 2` with `γ ∈ (0.5772, 0.5773)` and the Mathlib bounds on
  `ln 2` lies between 1.2703 and 1.2705;
* `variance_value`: `π²/2` between 4.9348 and 4.9349;
* `peak_height_sq`: `f(0)² = e^{−1}/(2π)`.
-/

namespace WikiPhysics.MoyalDistribution

open WikiPhysics

theorem change_of_variable (u r : ℝ) (hu : 0 < u) (hr : 0 < r) (hr2 : r ^ 2 = u)
    (E : ℝ) (hE : E = r) :
    E * Real.exp (-u / 2) / u = Real.exp (-u / 2) / r := by
  subst hE
  have hr0 : r ≠ 0 := ne_of_gt hr
  rw [← hr2]; field_simp; ring

theorem mode :
    HasDerivAt (fun l => l + Real.exp (-l)) (1 - Real.exp (-0)) 0 := by
  have h1 : HasDerivAt (fun l : ℝ => -l) (-1) 0 := by simpa using (hasDerivAt_id (0:ℝ)).neg
  have h2 := (hasDerivAt_id (0:ℝ)).add h1.exp
  convert h2 using 1
  simp; ring

theorem mode_zero : 1 - Real.exp (-0) = 0 := by simp

theorem mean_value (γ : ℝ) (h1 : 0.5772 < γ) (h2 : γ < 0.5773) :
    1.2703 < γ + Real.log 2 ∧ γ + Real.log 2 < 1.2705 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor <;> linarith

theorem variance_value : 4.9348 < Real.pi ^ 2 / 2 ∧ Real.pi ^ 2 / 2 < 4.9349 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem peak_height_sq :
    (Real.exp (-(0 + Real.exp (-0)) / 2) / Real.sqrt (2 * Real.pi)) ^ 2 =
      Real.exp (-1) / (2 * Real.pi) := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [div_pow, Real.sq_sqrt (le_of_lt hp), ← Real.exp_nat_mul]
  norm_num

end WikiPhysics.MoyalDistribution
