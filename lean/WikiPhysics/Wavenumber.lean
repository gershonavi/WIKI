import WikiPhysics.Basic

/-!
# Wavenumber — מספר גל

* `conversion_eV`, `conversion_K`, `conversion_GHz`: 1 cm⁻¹ in other units, from the exact SI constants.
* `ritz`: wavenumbers of 4→2 and 3→2 differ by that of 4→3; `hydrogen_lines`: numbers with R = 109677.583 cm⁻¹ (typed in).
* `beat`: the sum of two waves is an envelope with Δω/2, Δk/2 times a carrier.
* `damped_wave`: |e^{i(k′+ik″)x}| = e^{−k″x}; `metal`: ((1+i)a)² = 2 i a²; `evanescent`: 1 − 1.5²·sin²45° = −1/8.
* `raman`, `sodium`: arithmetic of the examples.

No experimental axiom: conversions rest on exact constants, and the spectral lines are illustrations typed in as numbers.
* `short_pulse`, `compact_disc`, `capillary_minimum` (at k² = ρg/σ both terms of v² are equal), `minimum_is_minimum`: v² ≥ 2√(gσ/ρ), in squared form.
* `tunnelling`: k'' for a barrier of 4.5 eV, by squares.
-/

namespace WikiPhysics.Wavenumber

noncomputable section

theorem conversion_GHz : c * 100 = 29.9792458e9 := by unfold c; norm_num

theorem conversion_eV : |h * c * 100 / e - (1.2398e-4 : ℝ)| < 1e-8 := by
  unfold h c e; rw [abs_lt]; constructor <;> norm_num

theorem conversion_K : |h * c * 100 / kB - (1.4388 : ℝ)| < 1e-4 := by
  unfold h c kB; rw [abs_lt]; constructor <;> norm_num

theorem ritz (R : ℝ) : R * (1 / 2 ^ 2 - 1 / 4 ^ 2) - R * (1 / 2 ^ 2 - 1 / 3 ^ 2) = R * (1 / 3 ^ 2 - 1 / 4 ^ 2) := by ring

theorem hydrogen_lines : |109677.583 * (5 / 36) - (15233.0 : ℝ)| < 0.1 ∧ |1e7 / (109677.583 * (7 / 144)) - (1875.6 : ℝ)| < 0.1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem beat (a b : ℝ) : Real.cos a + Real.cos b = 2 * Real.cos ((a - b) / 2) * Real.cos ((a + b) / 2) := by
  have h1 := Real.cos_add ((a + b) / 2) ((a - b) / 2)
  have h2 := Real.cos_sub ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at h1
  rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at h2
  rw [h1, h2]; ring

theorem damped_wave (k1 k2 x : ℝ) : ‖Complex.exp (Complex.I * ((k1 : ℂ) + k2 * Complex.I) * x)‖ = Real.exp (-(k2 * x)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem metal (a : ℂ) : ((1 + Complex.I) * a) ^ 2 = 2 * Complex.I * a ^ 2 := by
  linear_combination a ^ 2 * Complex.I_sq

theorem evanescent : 1 - 1.5 ^ 2 * (Real.sqrt 2 / 2) ^ 2 = -(1 / 8) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, h2]; norm_num

theorem raman : |1e7 / (1e7 / 532 - 1332) - (572.57 : ℝ)| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem sodium : |1e7 / 589.158 - 1e7 / 589.756 - (17.21 : ℝ)| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem short_pulse : |(1 / (30e-15 * (WikiPhysics.c * 100)) : ℝ) - 1112| < 1 := by unfold WikiPhysics.c; rw [abs_lt]; constructor <;> norm_num

theorem compact_disc : |(6250 / 18797 : ℝ) - 0.3325| < 0.0001 ∧ |(1e7 / 650 : ℝ) - 15385| < 1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

/-- with `x = g/k` and `y = σk/ρ`, `x y = gσ/ρ` does not depend on `k`, and `(x+y)² ≥ 4xy` -/
theorem minimum_is_minimum (x y : ℝ) : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]

theorem capillary_minimum : (366 : ℝ) ^ 2 < 998 * 9.81 / 0.0728 ∧ 998 * 9.81 / 0.0728 < (367 : ℝ) ^ 2 ∧
    (0.23 : ℝ) ^ 4 < 4 * 9.81 * 0.0728 / 998 ∧ 4 * 9.81 * 0.0728 / 998 < (0.232 : ℝ) ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem tunnelling : (1.08e10 : ℝ) ^ 2 < 2 * 9.1094e-31 * 4.5 * 1.602177e-19 / (1.054572e-34) ^ 2 ∧
    2 * 9.1094e-31 * 4.5 * 1.602177e-19 / (1.054572e-34) ^ 2 < (1.09e10 : ℝ) ^ 2 := by constructor <;> norm_num

end

end WikiPhysics.Wavenumber
