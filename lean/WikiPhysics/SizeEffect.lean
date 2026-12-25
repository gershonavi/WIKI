import WikiPhysics.Basic

/-!
# Size effect (אפקט הגודל)

No experimental axiom. Copper's `ρl = 6.6 × 10⁻¹⁶ Ω m²` and `ρ = 1.68 × 10⁻⁸ Ω m` are input numbers.

Exact checks:
* mean free path from the size-independent product `ρl`: for copper at room temperature
  `l = ρl/ρ` is between 39.2 and 39.3 nm;
* thick-film limit of Fuchs–Sondheimer: the kernel integral `∫₁^∞ (t⁻³ − t⁻⁵) dt`, after
  `u = 1/t`, is `∫₀¹ (u − u³) du = 1/4`, so `ρ₀/ρ ≈ 1 − 3(1 − p)/(8κ)`;
* inverting: for `0 ≤ ε < 1`, `1/(1 − ε) ≥ 1 + ε`, so `ρ/ρ₀ ≥ 1 + 3(1 − p)/(8κ)`;
* a 20 nm copper film has `κ = d/l` between 0.50 and 0.52, i.e. it is in the strong size-effect regime;
* Casimir: boundary-limited thermal conductivity `(1/3) C v L` doubles when the sample size doubles.
-/

namespace WikiPhysics.SizeEffect

open Real

theorem copper_mfp : 39.2e-9 < (6.6e-16 : ℝ) / 1.68e-8 ∧ (6.6e-16 : ℝ) / 1.68e-8 < 39.3e-9 := by
  constructor <;> norm_num

theorem kernel_integral : ∫ u in (0 : ℝ)..1, (u - u ^ 3) = 1 / 4 := by
  have h1 : IntervalIntegrable (fun u : ℝ => u) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun u : ℝ => u ^ 3) MeasureTheory.volume 0 1 :=
    (continuous_pow 3).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub h1 h2, integral_id, integral_pow]
  norm_num

theorem invert_bound (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1) : 1 + ε ≤ 1 / (1 - ε) := by
  have hpos : 0 < 1 - ε := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [sq_nonneg ε]

theorem copper_20nm : 0.50 < (20e-9 : ℝ) / 39.3e-9 ∧ (20e-9 : ℝ) / 39.2e-9 < 0.52 := by
  constructor <;> norm_num

theorem casimir (C v L : ℝ) : 1 / 3 * C * v * (2 * L) = 2 * (1 / 3 * C * v * L) := by ring

end WikiPhysics.SizeEffect
