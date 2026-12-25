import WikiPhysics.Basic

/-!
# Boundary element method (שיטת אלמנטי השפה)

**No experimental axiom**: the worked example is a numerical method checked
against a high-accuracy numerical reference (Read 1997, `C/(4πε₀a) = 0.3667874`),
not against a measurement.

Checks:
* `half_sphere_coefficient`: the free term `2πε² · 1/(4πε²) = 1/2` from the small
  hemisphere around a smooth boundary point;
* `self_term_triangle`: `∫₀^{π/4} sec θ dθ` is `log(1 + √2)`, written as the value of
  the antiderivative `log(sec θ + tan θ)` at `π/4` (`sec = √2`, `tan = 1`) minus its
  value 0 at 0;
* `plate_2x2`: with `ℓ = log(1 + √2)` taken as an input in `[0.8813, 0.8814]` and
  `√2` bounds, the 2×2 collocation sum `S = 2ℓ + 1 + 0.25/(0.5√2)` gives a capacitance
  `1/S` between 0.3208 and 0.3210;
* `richardson`: `2 · 0.36437 − 0.36154 = 0.36720`, within 0.15% of the reference;
* storage: `(6 · 100²)² · 8 = 28.8 × 10⁹` bytes.
-/

namespace WikiPhysics.BoundaryElementMethod

open WikiPhysics

theorem half_sphere_coefficient (ε : ℝ) (h : ε ≠ 0) :
    2 * Real.pi * ε ^ 2 * (1 / (4 * Real.pi * ε ^ 2)) = 1 / 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem self_term_triangle :
    Real.log (Real.sqrt 2 + 1) - Real.log (1 + 0) = Real.log (1 + Real.sqrt 2) := by
  rw [add_zero, Real.log_one, sub_zero, add_comm]

theorem plate_2x2 (ℓ s : ℝ) (hl1 : 0.8813 ≤ ℓ) (hl2 : ℓ ≤ 0.8814)
    (hs : 0 < s) (hs2 : s ^ 2 = 2) :
    0.3208 < 1 / (2 * ℓ + 1 + 0.25 / (0.5 * s)) ∧
    1 / (2 * ℓ + 1 + 0.25 / (0.5 * s)) < 0.3210 := by
  have s1 : 1.4142 < s := by nlinarith
  have s2 : s < 1.4143 := by nlinarith
  have hd : 0 < 0.5 * s := by positivity
  have t1 : 0.25 / (0.5 * s) < 0.35356 := by rw [div_lt_iff₀ hd]; nlinarith
  have t2 : 0.35354 < 0.25 / (0.5 * s) := by rw [lt_div_iff₀ hd]; nlinarith
  have hS : 0 < 2 * ℓ + 1 + 0.25 / (0.5 * s) := by linarith
  constructor
  · rw [lt_div_iff₀ hS]; nlinarith
  · rw [div_lt_iff₀ hS]; nlinarith

theorem richardson : (2:ℝ) * 0.36437 - 0.36154 = 0.36720 ∧
    |(0.36720:ℝ) - 0.3667874| < 0.0015 * 0.3667874 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem storage : ((6:ℕ) * 100 ^ 2) ^ 2 * 8 = 28800000000 := by norm_num

end WikiPhysics.BoundaryElementMethod
