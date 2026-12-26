import Mathlib

/-!
# Prandtl (pitot-static) tube

Theory: incompressible p0 - p = ρv²/2; compressible isentropic stagnation
p0/p = (1 + (γ-1)M²/2)^{γ/(γ-1)}, whose binomial terms give
p0 - p = (ρv²/2)(1 + M²/4 + (2-γ)M⁴/24 + ...).

Checked: the Bernoulli step, the second- and third-order binomial coefficients
(as algebraic identities), and the worked numbers. The exact power
1.0592^{1/3.5} is taken from the article's decimal value 1.01657, not proved here.

No experimental axiom.
-/

namespace WikiPhysics.PrandtlTube

noncomputable section

theorem stagnation (p ρ v p0 : ℝ) (h : p + ρ * v ^ 2 / 2 = p0 + ρ * 0 ^ 2 / 2) :
    p0 - p = ρ * v ^ 2 / 2 := by linear_combination -h

/-- second binomial term n(n-1)/2 · x², x = (γ-1)M²/2, n = γ/(γ-1), divided by γM²/2 equals M²/4 -/
theorem second_term (γ M : ℝ) (hγ : γ - 1 ≠ 0) (hg : γ ≠ 0) (hM : M ≠ 0) :
    (γ / (γ - 1)) * (γ / (γ - 1) - 1) / 2 * ((γ - 1) * M ^ 2 / 2) ^ 2 / (γ * M ^ 2 / 2) = M ^ 2 / 4 := by
  have h1 : γ / (γ - 1) - 1 = 1 / (γ - 1) := by first | (field_simp; ring) | field_simp
  rw [h1]
  first | (field_simp; ring) | field_simp

/-- third binomial term divided by γM²/2 equals (2-γ)M⁴/24 -/
theorem third_term (γ M : ℝ) (hγ : γ - 1 ≠ 0) (hg : γ ≠ 0) (hM : M ≠ 0) :
    (γ / (γ - 1)) * (γ / (γ - 1) - 1) * (γ / (γ - 1) - 2) / 6 * ((γ - 1) * M ^ 2 / 2) ^ 3
      / (γ * M ^ 2 / 2) = (2 - γ) * M ^ 4 / 24 := by
  have h1 : γ / (γ - 1) - 1 = 1 / (γ - 1) := by first | (field_simp; ring) | field_simp
  have h2 : γ / (γ - 1) - 2 = (2 - γ) / (γ - 1) := by first | (field_simp; ring) | field_simp
  rw [h1, h2]
  first | (field_simp; ring) | field_simp

theorem air_third : (2 - (1.4 : ℝ)) / 24 = 1 / 40 := by norm_num

/-- wind tunnel: v² = 2·500/1.225 ≈ 816.3, v between 28.57 and 28.58 m/s -/
theorem tunnel : 28.57 < Real.sqrt (2 * 500 / 1.225) ∧ Real.sqrt (2 * 500 / 1.225) < 28.58 := by
  constructor
  · rw [show (28.57 : ℝ) = Real.sqrt (28.57 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (28.58 : ℝ) = Real.sqrt (28.58 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- aircraft: incompressible estimate between 98.9 and 99.0 m/s -/
theorem aircraft_incompressible :
    98.9 < Real.sqrt (2 * 6000 / 1.225) ∧ Real.sqrt (2 * 6000 / 1.225) < 99.0 := by
  constructor
  · rw [show (98.9 : ℝ) = Real.sqrt (98.9 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (99.0 : ℝ) = Real.sqrt (99.0 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- exact Mach number from 1 + 0.2 M² = 1.01657: M between 0.2878 and 0.2879 -/
theorem aircraft_mach : 0.2878 < Real.sqrt (5 * 0.01657) ∧ Real.sqrt (5 * 0.01657) < 0.2879 := by
  constructor
  · rw [show (0.2878 : ℝ) = Real.sqrt (0.2878 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (0.2879 : ℝ) = Real.sqrt (0.2879 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- incompressible error at M = 0.3 by the M²/8 rule: 1.125 % -/
theorem error_rule : (0.3 : ℝ) ^ 2 / 8 = 0.01125 := by norm_num

end

end WikiPhysics.PrandtlTube
