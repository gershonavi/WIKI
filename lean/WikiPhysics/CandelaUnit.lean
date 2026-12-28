import WikiPhysics.Basic

/-!
# Candela — קנדלה

* No experimental axiom: K_cd = 683 lm/W is exact by definition, and the lamps are given numbers.
* `wavelength`: c/540 THz between 555.17 and 555.18 nm. `photons`: 1 cd is about 4.09 × 10¹⁵ photons per second and sr.
* `cone`: ∫₀^θ 2π sin = 2π(1 − cos θ). `isotropic`, `beam60`: 800 lm in all directions and in a 60° half-angle.
* `comparison`: equal illuminance gives I₂ = I₁(r₂/r₁)²; `sixteen`: the worked example.
* `platinum_1967`: 1/600000 m² is 1/60 cm². `night_peak`: 683/0.402. `candle`: the efficacy of a candle.
* Not proved: the value 60 cd/cm² from Planck's law (computed numerically with a Gaussian fit of V(λ)).
-/

namespace WikiPhysics.CandelaUnit

noncomputable section

def Kcd : ℝ := 683

theorem wavelength : (555.17e-9 : ℝ) < c / 540e12 ∧ c / 540e12 < (555.18e-9 : ℝ) := by
  unfold c; constructor <;> norm_num

theorem photons : (4.09e15 : ℝ) < 1 / Kcd / (h * 540e12) ∧ 1 / Kcd / (h * 540e12) < (4.1e15 : ℝ) := by
  unfold Kcd h; constructor <;> norm_num

theorem cone (t : ℝ) : (∫ x in (0 : ℝ)..t, 2 * Real.pi * Real.sin x) = 2 * Real.pi * (1 - Real.cos t) := by
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero]

theorem isotropic : (63.6 : ℝ) < 800 / (4 * Real.pi) ∧ 800 / (4 * Real.pi) < (63.7 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 4 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; norm_num at *; linarith
  · rw [div_lt_iff₀ hp]; norm_num at *; linarith

theorem beam60 : 800 / (2 * Real.pi * (1 - Real.cos (Real.pi / 3))) = 800 / Real.pi := by
  rw [Real.cos_pi_div_three]; congr 1; ring

theorem comparison (I1 I2 r1 r2 : ℝ) (h2 : r2 ≠ 0) (h : I1 / r1 ^ 2 = I2 / r2 ^ 2) :
    I2 = I1 * (r2 / r1) ^ 2 := by
  have h3 : I2 = I1 / r1 ^ 2 * r2 ^ 2 := by rw [h, div_mul_cancel₀ _ (pow_ne_zero 2 h2)]
  rw [h3, div_pow]; ring

theorem sixteen : (1 : ℝ) * (2 / 0.5) ^ 2 = 16 := by norm_num

theorem lux : (0.44 : ℝ) < 1 / 1.5 ^ 2 ∧ 1 / 1.5 ^ 2 < (0.45 : ℝ) := by constructor <;> norm_num

theorem platinum_1967 : (1 / 600000 : ℝ) * 10000 = 1 / 60 := by norm_num

theorem night_peak : (1698 : ℝ) < Kcd / 0.402 ∧ Kcd / 0.402 < (1700 : ℝ) := by
  unfold Kcd; constructor <;> norm_num

theorem candle : (0.138 : ℝ) < 4 * 3.1416 / (7.8 / 3600 * 42000) ∧
    4 * 3.1416 / (7.8 / 3600 * 42000) < (0.139 : ℝ) := by constructor <;> norm_num

end

end WikiPhysics.CandelaUnit
