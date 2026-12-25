import Mathlib

/-!
# Temperature coefficient of electrical resistance

No experimental axiom: the coefficients used (annealed copper α₂₀ = 0.00393 /K,
IEC 60751 platinum A = 3.9083e-3 /°C, B = -5.775e-7 /°C², a typical NTC with
B = 3950 K) are standard or illustrative values used as definitions; the file checks
the algebra and the arithmetic of the article.
-/

namespace WikiPhysics.TemperatureCoefficientResistance

open Real

/-- Linear model `R(T) = R0 (1 + α (T - T0))`. -/
def Rlin (R0 α T0 T : ℝ) : ℝ := R0 * (1 + α * (T - T0))

/-- Copper winding: 10 Ω at 20 °C, heated to 80 °C ⇒ 12.358 Ω. -/
theorem winding_example : Rlin 10 (393 / 100000) 20 80 = 12358 / 1000 := by
  unfold Rlin; norm_num

/-- Changing the reference temperature: `α₁ = α₀ / (1 + α₀ (T₁ - T₀))`. -/
theorem alpha_shift (R0 α T0 T1 : ℝ) (hR : R0 ≠ 0) (h : 1 + α * (T1 - T0) ≠ 0) :
    (R0 * α) / Rlin R0 α T0 T1 = α / (1 + α * (T1 - T0)) := by
  unfold Rlin
  field_simp

/-- Copper referred to 0 °C: `0.00393 / (1 - 20·0.00393) ∈ (0.004265, 0.004266)`. -/
theorem copper_alpha0 : (4265 / 1000000 : ℝ) < (393 / 100000) / (1 + (393 / 100000) * (0 - 20)) ∧
    (393 / 100000 : ℝ) / (1 + (393 / 100000) * (0 - 20)) < 4266 / 1000000 := by
  constructor <;> norm_num

/-- The "inferred zero" of copper: `1/α₂₀ - 20 ∈ (234.4, 234.5)` °C. -/
theorem copper_inferred_zero : (2344 / 10 : ℝ) < 1 / (393 / 100000) - 20 ∧
    (1 : ℝ) / (393 / 100000) - 20 < 2345 / 10 := by
  constructor <;> norm_num

/-- Pt100 (Callendar–Van Dusen, t ≥ 0): R(100 °C) = 138.5055 Ω exactly. -/
theorem pt100_at_100 :
    (100 : ℝ) * (1 + (39083 / 10000000) * 100 + (-(5775 / 10000000000)) * 100 ^ 2) = 1385055 / 10000 := by
  norm_num

/-- NTC thermistor `R(T) = R0 exp(B (1/T - 1/T0))`: derivative. -/
theorem ntc_hasDerivAt (R0 B T0 T : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun T => R0 * Real.exp (B * (T⁻¹ - T0⁻¹)))
      (R0 * Real.exp (B * (T⁻¹ - T0⁻¹)) * (B * (-(T ^ 2)⁻¹))) T := by
  have h1 := ((hasDerivAt_inv hT).sub_const T0⁻¹).const_mul B
  have h2 := (h1.exp).const_mul R0
  exact h2.congr_deriv (by ring)

/-- Hence its temperature coefficient is `α = (1/R) dR/dT = -B / T²`. -/
theorem ntc_alpha (R0 B T0 T : ℝ) (hR : R0 ≠ 0) (hT : T ≠ 0) :
    (R0 * Real.exp (B * (T⁻¹ - T0⁻¹)) * (B * (-(T ^ 2)⁻¹))) /
      (R0 * Real.exp (B * (T⁻¹ - T0⁻¹))) = -B / T ^ 2 := by
  have he : Real.exp (B * (T⁻¹ - T0⁻¹)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- NTC with B = 3950 K at 25 °C: `α = -3950 / 298.15² ∈ (-0.0445, -0.0444)` /K. -/
theorem ntc_example : (-445 / 10000 : ℝ) < -3950 / (29815 / 100) ^ 2 ∧
    (-3950 : ℝ) / (29815 / 100) ^ 2 < -444 / 10000 := by
  constructor <;> norm_num

/-- Ideal metal above the Debye temperature, `ρ = C T`: `α = 1/T`. -/
theorem ideal_metal (C T : ℝ) (hC : C ≠ 0) (hT : T ≠ 0) : C / (C * T) = 1 / T := by
  field_simp

end WikiPhysics.TemperatureCoefficientResistance
