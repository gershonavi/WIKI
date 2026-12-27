import WikiPhysics.Basic

/-!
# Tribology — טריבולוגיה

* `amontons`: with real area N/H and shear strength τ, F = (τ/H) N; the apparent area does not appear;
* `real_area`: the numbers of the 10 kg steel block;
* `area_over_load`: for exponentially distributed summits, load e^(−d/s)·C_f and area e^(−d/s)·C_a have a ratio free of d;
* `archard_junction`, `archard_example`, `reye`: volume per unit distance of one junction, the worked example, Reye's form;
* `petrov`, `petrov_example`: the bearing formula and 0.0246 < μ < 0.0248;
* `tomlinson_threshold`: the second derivative at the barrier is negative exactly when 4π²U/(k a²) > 1; `tomlinson_example`.

**No experimental axiom**: friction coefficients depend on surface preparation, and the adhesion theory gives only their order of
magnitude, so no measured value is claimed to be reproduced. **Not checked:** the integrals of the rough-surface model, the
Reynolds equation, the Stribeck curve (schematic in the figure), and the economic estimates.
-/

namespace WikiPhysics.Tribology

open Real

noncomputable section

theorem amontons (τ H N : ℝ) : τ * (N / H) = τ / H * N := by ring

theorem real_area : (10 * 9.8 / 2e9 : ℝ) = 4.9e-8 ∧ (4.9e-8 / 1e-2 : ℝ) = 4.9e-6 := by constructor <;> norm_num

theorem area_over_load (d s Ca Cf : ℝ) (hC : Cf ≠ 0) :
    Real.exp (-(d / s)) * Ca / (Real.exp (-(d / s)) * Cf) = Ca / Cf :=
  mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem archard_junction (r H : ℝ) (hr : r ≠ 0) (hH : H ≠ 0) :
    (2 / 3 * π * r ^ 3) / (2 * r) = (π * r ^ 2 * H) / (3 * H) := by
  first | (field_simp; ring) | field_simp

theorem archard_example : (1.6e-9 : ℝ) < 1e-5 * 100 * 1e4 / (3 * 2e9) ∧ (1e-5 * 100 * 1e4 / (3 * 2e9) : ℝ) < 1.7e-9 := by
  constructor <;> norm_num

theorem reye (K N s H μ : ℝ) (hH : H ≠ 0) (hμ : μ ≠ 0) :
    K * N * s / (3 * H) = K / (3 * μ * H) * (μ * N * s) := by
  first | (field_simp; ring) | field_simp

theorem petrov (η n R L c P : ℝ) (hR : R ≠ 0) (hL : L ≠ 0) (hc : c ≠ 0) (hP : P ≠ 0) :
    (η * (2 * π * R * n) / c) * (2 * π * R * L) / (P * (2 * R * L)) = 2 * π ^ 2 * (η * n / P) * (R / c) := by
  first | (field_simp; ring) | field_simp

theorem petrov_example : 0.0246 < 2 * π ^ 2 * (0.05 * 50 / 2e6) * 1000 ∧ 2 * π ^ 2 * (0.05 * 50 / 2e6) * 1000 < 0.0248 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have a : (9.86 : ℝ) < π ^ 2 := by nlinarith
  have b : π ^ 2 < (9.88 : ℝ) := by nlinarith
  constructor <;> nlinarith

/-- Second derivative of −U cos(2πx/a) + k x²/2 at x = a/2 is k − 4π²U/a². -/
theorem tomlinson_threshold (U k a : ℝ) (hk : 0 < k) (ha : 0 < a) :
    k - 4 * π ^ 2 * U / a ^ 2 < 0 ↔ 1 < 4 * π ^ 2 * U / (k * a ^ 2) := by
  have ha2 : 0 < a ^ 2 := by positivity
  rw [sub_neg, lt_div_iff₀ ha2, lt_div_iff₀ (mul_pos hk ha2), one_mul]

theorem tomlinson_example : 0.0158 < 0.1 * 2.5 ^ 2 / (4 * π ^ 2) ∧ 0.1 * 2.5 ^ 2 / (4 * π ^ 2) < 0.0159 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have a : (9.86 : ℝ) < π ^ 2 := by nlinarith
  have b : π ^ 2 < (9.88 : ℝ) := by nlinarith
  have p : 0 < 4 * π ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

end

end WikiPhysics.Tribology
